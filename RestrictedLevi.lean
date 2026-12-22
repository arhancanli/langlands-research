import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs

noncomputable section
namespace QV.Restricted

/- Saturation for subsets of simple roots. The lattice map L can have
a central cokernel with torsion of order prime to p. -/
variable {B L : Type*} [AddCommGroup B] [AddCommGroup L]

def SatAt (p : ℕ) (f : B →+ L) :=
  ∀ y, p • y ∈ Set.range f → y ∈ Set.range f

def SubSatAt (p : ℕ) (U : Set B) :=
  ∀ x, p • x ∈ U → x ∈ U

theorem sublattice {p : ℕ} {f : B →+ L} (hf : Function.Injective f)
    (h : SatAt p f) (U : Set B) (hu : SubSatAt p U) :
    SubSatAt p (f '' U) := by
  rintro y ⟨x, hx, hy⟩
  obtain ⟨z, rfl⟩ := h y ⟨x, hy⟩
  have eq : x = p • z := hf (hy.trans (map_nsmul f p z).symm)
  exact ⟨z, hu z (eq ▸ hx), rfl⟩

def coordinatePlane {ι : Type*} (s : Set ι) : Set (ι → ℤ) :=
  {a | ∀ i, i ∉ s → a i = 0}

theorem coordinates {ι : Type*} (s : Set ι) {p : ℕ} (hp : p ≠ 0) :
    SubSatAt p (coordinatePlane s) := by
  intro x hx i hi
  have h : (p : ℤ) * x i = 0 := by simpa [Pi.smul_apply] using hx i hi
  exact (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hp)

theorem levi {ι : Type*} (s : Set ι) {p : ℕ} (hp : p ≠ 0)
    {f : (ι → ℤ) →+ L} (hf : Function.Injective f) (h : SatAt p f) :
    SubSatAt p (f '' coordinatePlane s) :=
  sublattice hf h _ (coordinates s hp)

/- On P¹ write d for the degree on any weight line. -/
def h0 (d : ℤ) : ℤ := max (d+1) 0
def h1 (d : ℤ) : ℤ := max (-d-1) 0

theorem rr (d : ℤ) : h1 d - h0 d = -d-1 := by
  unfold h1 h0
  omega

def residual (ds : List ℤ) : ℤ :=
  (ds.map h1).sum - (ds.map h0).sum

theorem rr_list (ds : List ℤ) : residual ds = -ds.sum - ds.length := by
  induction ds with
  | nil => simp [residual]
  | cons d ds ih =>
    unfold residual at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := rr d
    omega

theorem balanced (ds : List ℤ) (h : ds.sum = 0) :
    residual ds = -(ds.length : ℤ) := by
  rw [rr_list, h]; omega

end QV.Restricted
