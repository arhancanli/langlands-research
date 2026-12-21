import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Character calculation on a positive weight of the standard module.
The natural-number input b is half the dimension of the actual fixed space. -/
namespace QV.Strings
open Finset

def copies (d h : ℕ) : ℤ := if h < d ∧ d%2 ≠ h%2 then 1 else 0

theorem drop (d h : ℕ) :
    copies d h - copies d (h+2) = if d = h+1 then 1 else 0 := by
  unfold copies
  split_ifs <;> omega

theorem cancel (d h : ℕ) (hp : 0 < h) :
    copies d (h-1) - copies d (h+1) = if d = h then 1 else 0 := by
  have r := drop d (h-1)
  rwa [show h-1+2=h+1 by omega, show h-1+1=h by omega] at r

variable {ι : Type*} (I : Finset ι) (d b : ι → ℕ)

def exponent (h : ℕ) : ℕ := ∑ i ∈ I, if d i = h then b i else 0

theorem determinant_exponent (h : ℕ) (hp : 0 < h) :
    ∑ i ∈ I, (2 * (b i : ℤ)) * (copies (d i) (h-1) - copies (d i) (h+1)) =
      2 * (exponent I d b h : ℤ) := by
  unfold exponent
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cancel _ h hp]
  by_cases hi : d i = h <;> simp [hi]

theorem exponent_pos (h : ℕ) :
    0 < exponent I d b h ↔ ∃ i ∈ I, d i = h ∧ 0 < b i := by
  unfold exponent
  constructor
  · intro hp
    by_contra hex
    have hz : ∑ i ∈ I, (if d i = h then b i else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      split
      · rename_i heq
        exact Nat.eq_zero_of_not_pos fun hb => hex ⟨i, hi, heq, hb⟩
      · rfl
    omega
  · rintro ⟨i, hi, heq, hb⟩
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, by simpa [heq]⟩

/-- On a maximal constant interval, S is 0 if the start arrow from
weight zero is square, 1 in all other cases. The end and start can agree. -/
theorem endpoint_character (s t h : ℕ) (S : ℤ) (a : ℕ → ℤ)
    (left : a h - a (h+2) = if h = t then 1 else 0)
    (right : a (h-2) - a h = if h = s then S else 0) :
    a (h-2) - a (h+2) =
      (if h = s then 1 + S else 0) +
      ((if h = t then 1 else 0) - (if h = s then 1 else 0)) := by
  split_ifs at * <;> omega

theorem first_character (t : ℕ) (a : ℕ → ℤ)
    (right : a 1 - a 3 = if t = 1 then 1 else 0) :
    a 1 + 1 - a 3 = 2 + ((if t = 1 then 1 else 0) - 1) := by
  omega

end QV.Strings
