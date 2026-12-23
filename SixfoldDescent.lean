import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic

noncomputable section
namespace QV.Sixfold

open Function

variable {α β ι G : Type*}

theorem fixed_by_labels (σ : ι → ι) (l : ι → α) (hl : Injective l)
    (h : ∀ i, l (σ i) = l i) : ∀ i, σ i = i :=
  fun i => hl (h i)

/-- A Frobenius test may order the two polynomials either way. -/
theorem split_fixed (x y : α) (g : α → α) (u v : α)
    (h : x=u ∨ x=v) (hu : g u = u) (hv : g v = v)
    (k : y=u ∨ y=v) : g x = x ∧ g y = y := by
  constructor
  · rcases h with rfl | rfl <;> assumption
  · rcases k with rfl | rfl <;> assumption

theorem descent (x y : α) (act : G → α → α) (test : G → Prop)
    (enough : ∀ g, ∃ f, test f ∧ act g = act f)
    (localFixed : ∀ f, test f → ∃ u v,
      (x=u ∨ x=v) ∧ (y=u ∨ y=v) ∧ act f u=u ∧ act f v=v) :
    ∀ g, act g x=x ∧ act g y=y := by
  intro g
  obtain ⟨f,hf,he⟩ := enough g
  obtain ⟨u,v,h,k,hu,hv⟩ := localFixed f hf
  rw [he]
  exact split_fixed x y _ u v h hu hv k

theorem descend_transpose (x y : α) (a b : α → β)
    (h : a x = b x) (k : a y = b y)
    (flip : β → β) (hf : flip (a x) = a y) : flip (b x) = b y := by
  rw [← h,← k,hf]

/-- A unitary determinant cannot move to a different value under
reciprocal conjugation. -/
theorem same_phase {K : Type*} [CommGroup K] (a b : K) (c : K → K)
    (ha : c a * a = 1) (h : (c a)⁻¹=b) : a=b := by
  rw [← h, eq_inv_iff_mul_eq_one]
  rwa [mul_comm]

theorem opposite_exponents (u v : ℤ) (h : u+v=0) (hne : u≠0) :
    (1 ≤ u ∧ v ≤ -1) ∨ (1 ≤ v ∧ u ≤ -1) := by omega

end QV.Sixfold
