import WVertical

noncomputable section
namespace QV.Wild

variable {G E B H : Type*} [Group G] [Group E] [Group B] [Group H]

def defect (s : G → E) (x y : G) := s x * s y * (s (x*y))⁻¹

theorem defect_kernel (p : E →* B) (q : G →* B) {s : G → E}
    (hs : ∀ x, p (s x) = q x) (x y : G) : defect s x y ∈ p.ker := by
  simp [MonoidHom.mem_ker,defect,hs,← mul_assoc]

theorem defect_law (s : G → E) (x y z : G) :
    defect s x y * defect s (x*y) z =
      (s x * defect s y z * (s x)⁻¹) * defect s x (y*z) := by
  simp only [defect,mul_assoc x y]
  group

def adjusts (s u : G → E) := ∀ x y, u (x*y) =
    u x * (s x * u y * (s x)⁻¹) * defect s x y

theorem local_trivialization (p : E →* B) (q : G →* B)
    (s : G → E) (hs : ∀ x, p (s x) = q x) (ι : H →* G) (l : H →* E)
    (hp : p.comp l = q.comp ι) :
    ∃ d, adjusts (s ∘ ι) d ∧ ∀ x, d x ∈ p.ker := by
  refine ⟨fun x => l x * (s (ι x))⁻¹, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply,defect,map_mul]
    group
  · intro x
    have he : p (l x) = q (ι x) := DFunLike.congr_fun hp x
    simp [MonoidHom.mem_ker,hs,he]

def corrected (s u : G → E) (hc : adjusts s u) : G →* E :=
  MonoidHom.mk' (fun x => u x * s x) (by
    intro x y
    rw [hc x y,defect]
    group)

theorem trivialized_lift (p : E →* B) (q : G →* B)
    {s u : G → E} (hs : ∀ x, p (s x) = q x)
    (hu : ∀ x, u x ∈ p.ker) (hc : adjusts s u) :
    p.comp (corrected s u hc) = q := by
  ext x
  change p (u x * s x) = q x
  rw [map_mul,MonoidHom.mem_ker.mp (hu x),one_mul,hs]

theorem exact_after_restriction {K : Type*} [Group K]
    (p : E →* B) (q : G →* B)
    {s : G → E} (hs : ∀ x, p (s x) = q x) (ι : H →* G) (l : H →* E)
    (hp : p.comp l = q.comp ι)
    (ρ : K →* G) (j : H →* K) (hc : ρ.comp j = ι)
    (h1 : ∀ g : K →* E, p.comp g = q.comp ρ → surjectiveH1 p g j)
    (h2 : (∃ d, adjusts (s ∘ ι) d ∧ ∀ x, d x ∈ p.ker) →
      ∃ u, adjusts (s ∘ ρ) u ∧ ∀ x, u x ∈ p.ker) :
    ∃ f : K →* E, p.comp f = q.comp ρ ∧ f.comp j = l := by
  obtain ⟨u,hu,hk⟩ := h2 (local_trivialization p q s hs ι l hp)
  let g := corrected (s ∘ ρ) u hu
  have hg : p.comp g = q.comp ρ := trivialized_lift p _ (fun x => hs (ρ x)) hk hu
  have he : p.comp l = p.comp (g.comp j) := by
    rw [hp,← MonoidHom.comp_assoc,hg,MonoidHom.comp_assoc,hc]
  obtain ⟨f,hf,hl⟩ := vertical_exact p g j (h1 g hg) l he
  exact ⟨f,hf.trans hg,hl⟩

end QV.Wild
