import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

noncomputable section
namespace QV.Wild

/- A degree-two obstruction is represented by a defect of a
set-theoretic lift. Triviality gives a genuine lift. The next
adjustment brings its restriction to the given vertical lift. -/

variable {G E B H : Type*} [Group G] [Group E] [Group B] [Group H]

def discrepancy (f g : G →* E) (x : G) := f x * (g x)⁻¹

def crossed (g : G →* E) (d : G → E) :=
  ∀ x y, d (x*y) = d x * g x * d y * (g x)⁻¹

theorem discrepancy_crossed (f g : G →* E) : crossed g (discrepancy f g) := by
  intro x y
  simp only [discrepancy, map_mul, mul_inv_rev]
  group

theorem discrepancy_kernel (p : E →* B) (f g : G →* E)
    (h : p.comp f = p.comp g) (x : G) : discrepancy f g x ∈ p.ker := by
  have he : p (f x) = p (g x) := DFunLike.congr_fun h x
  simp [MonoidHom.mem_ker, discrepancy,he]

def twisted (g : G →* E) (d : G → E) (hc : crossed g d) : G →* E :=
  MonoidHom.mk' (fun x => d x * g x) (by
    intro x y
    rw [hc x y, map_mul]
    group)

theorem same_projection (p : E →* B) (g : G →* E) {d : G → E} (hc : crossed g d)
    (hk : ∀ x, d x ∈ p.ker) : p.comp (twisted g d hc) = p.comp g := by
  ext x
  change p (d x*g x) = p (g x)
  rw [map_mul,MonoidHom.mem_ker.mp (hk x), one_mul]

def gauge (g : G →* E) (d : G → E) (a : E) (x : G) :=
  a * d x * g x * a⁻¹ * (g x)⁻¹

theorem gauge_crossed (g : G →* E) {d : G → E} (hc : crossed g d)
    (a : E) : crossed g (gauge g d a) := by
  intro x y
  simp only [gauge, hc x y, map_mul,mul_inv_rev]
  group

theorem gauge_kernel (p : E →* B) (g : G →* E) {d : G → E}
    (hk : ∀ x, d x ∈ p.ker) {a : E} (ha : a ∈ p.ker) (x : G) :
    gauge g d a x ∈ p.ker := by
  simp [MonoidHom.mem_ker,gauge,MonoidHom.mem_ker.mp ha,MonoidHom.mem_ker.mp (hk x)]

def surjectiveH1 (p : E →* B) (g : G →* E) (ι : H →* G) :=
  ∀ c, crossed (g.comp ι) c → (∀ x, c x ∈ p.ker) →
    ∃ d, crossed g d ∧ (∀ x, d x ∈ p.ker) ∧
    ∃ a ∈ p.ker, ∀ x, c x = gauge g d a (ι x)

theorem vertical_exact (p : E →* B) (g : G →* E) (ι : H →* G)
    (h1 : surjectiveH1 p g ι) (l : H →* E)
    (hp : p.comp l = p.comp (g.comp ι)) :
    ∃ f : G →* E, p.comp f = p.comp g ∧ f.comp ι = l := by
  obtain ⟨d,hd,hm,a,ha,hc⟩ := h1 _ (discrepancy_crossed l (g.comp ι))
    (discrepancy_kernel p _ _ hp)
  refine ⟨twisted g _ (gauge_crossed g hd a),
    same_projection p g _ (gauge_kernel p g hm ha), ?_⟩
  ext x
  change gauge g d a (ι x) * g (ι x) = l x
  rw [← hc]
  simp [discrepancy]

end QV.Wild
