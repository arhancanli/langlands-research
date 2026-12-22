import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace QV.Direct

/-! Simple joint lines and recovery from a visible insertion. -/
open Finset
variable {K R X : Type*} [Field K]

/-- A nonzero simultaneous eigenvector for a separating list of diagonal
multipliers has exactly one nonzero coordinate. No normality is used. -/
theorem one_coordinate (f : R → X → K)
    (sep : ∀ x y, (∀ r, f r x = f r y) → x = y)
    {v : X → K} (hv : v ≠ 0) {χ : R → K}
    (eig : ∀ r x, f r x * v x = χ r * v x) :
    ∃ x, v x ≠ 0 ∧ (∀ r, f r x = χ r) ∧ ∀ y, v y ≠ 0 → y = x := by
  have h : ∃ x, v x ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨x,hx⟩ := h
  have val : ∀ y, v y ≠ 0 → ∀ r, f r y = χ r :=
    fun y hy r => mul_right_cancel₀ hy (eig r y)
  refine ⟨x,hx,val x hx,?_⟩
  intro y hy
  exact sep y x (fun r => (val y hy r).trans (val x hx r).symm)

variable [Fintype X] [DecidableEq X]

/-- Interpolation over the full fibre by a polynomial in separating
operators, with a distinct test allowed for every other label. -/
theorem point_projector (f : R → X → K) (x : X)
    (sep : ∀ y, y ≠ x → ∃ r, f r y ≠ f r x) :
    ∃ t : {y : X // y ≠ x} → R, ∀ y : X,
      (∏ j : {y : X // y ≠ x}, (f (t j) y - f (t j) j.val) /
        (f (t j) x - f (t j) j.val)) = if y = x then 1 else 0 := by
  choose t ht using (show ∀ j : {y : X // y ≠ x}, ∃ r, f r j.val ≠ f r x
    from fun j => sep _ j.property)
  refine ⟨t,?_⟩
  intro y
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    exact prod_eq_one fun j _ => div_self (sub_ne_zero.mpr (ht j).symm)
  · rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ (⟨y,h⟩ : {y : X // y ≠ x})) (by simp)

/-- A scalar on the geometric side can be recovered from the mixed
coefficient matrix as soon as both lists interpolate. -/
theorem recover_insertion {I J : Type*} (u : I → X → K) (v : J → X → K)
    (d : X → K) (hd : ∀ x, d x ≠ 0)
    (hu : Function.Surjective u) (hv : ∀ x, ∃ j, v j x ≠ 0)
    (f g : X → K)
    (he : ∀ i j, (∑ x, d x * u i x * v j x * f x) =
                 (∑ x, d x * u i x * v j x * g x)) :
    f = g := by
  ext x
  obtain ⟨i,hi⟩ := hu (fun y => if y = x then 1 else 0)
  obtain ⟨j,hj⟩ := hv x
  have h := he i j
  rw [hi, sum_eq_single x, sum_eq_single x] at h
  · simpa [hd x, hj] using h
  · intro y _ hy; simp [hy]
  · simp
  · intro y _ hy; simp [hy]
  · simp

end QV.Direct
