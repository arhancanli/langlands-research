import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Removal of a constant modulus twist on each weight string. -/
namespace QV.Enhancement

theorem square_shift {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (hw : ∑ j ∈ s, w j = 0) :
    ∑ j ∈ s, (a + w j)^2 = (∑ j ∈ s, (w j)^2) + s.card * a^2 := by
  have h : ∀ j, (a + w j)^2 = (w j)^2 + (2*a) * w j + a^2 := fun j => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

theorem compact_factor {ι J : Type*} (s : Finset ι) (W : ι → Finset J)
    (w : ι → J → ℝ) (a : ι → ℝ) (hw : ∀ i ∈ s, ∑ j ∈ W i, w i j = 0)
    (hne : ∀ i ∈ s, (W i).Nonempty)
    (h : ∑ i ∈ s, ∑ j ∈ W i, (a i + w i j)^2 =
         ∑ i ∈ s, ∑ j ∈ W i, (w i j)^2) :
    ∀ i ∈ s, a i = 0 := by
  have he := Finset.sum_congr (rfl : s = s) fun i hi =>
    square_shift (W i) (w i) (a i) (hw i hi)
  rw [Finset.sum_add_distrib, h] at he
  have hz := (add_eq_left.mp he.symm)
  have eq := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ s) =>
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (W i).card) (sq_nonneg (a i))).mp hz
  intro i hi
  have hp : 0 < ((W i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i hi))
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (eq i hi)).resolve_left hp.ne')

end QV.Enhancement
