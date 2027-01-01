import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Dyadic

open Finset

/-- The two conjugates of the chosen element in the quadratic field. -/
theorem norm_two {F : Type*} [Field F] [CharZero F] (s : F) (hs : s^2 = -7) :
    ((1+s)/2)*((1-s)/2) = 2 := by
  calc
    _ = (1-s^2)/4 := by ring
    _ = 2 := by rw [hs]; norm_num

/-- A primitive eighth root supplies a square root at every deep level. -/
theorem eighth_root {F : Type*} [Field F] (z : F) (hz : z^4 = -1) :
    (z - z^3)^2 = 2 := by
  calc
    _ = z^2 - 2*z^4 + z^2*z^4 := by ring
    _ = 2 := by rw [hz]; ring

variable {ι C : Type*} [CommGroup C]

/-- The ratio of the two split contributions is the square on the
chosen side divided by the character evaluated at the norm. -/
theorem split_ratio (a b : C) : a / b = a^2 / (a*b) := by
  rw [div_eq_div_iff_mul_eq_mul]
  simp [pow_two, mul_assoc]

/-- Only the norm values outside the fixed places have to be squares.
The products here are already the local character values. -/
theorem extract_square [DecidableEq ι] (s t : Finset ι) (disj : Disjoint s t) (a b root : ι → C)
    (reciprocity : (∏ i ∈ s ∪ t, a i / b i) = 1)
    (outside : ∀ i ∈ t, a i * b i = root i ^ 2) :
    (∏ i ∈ s, a i * b i) =
      ((∏ i ∈ s ∪ t, a i) / (∏ i ∈ t, root i)) ^ 2 := by
  have he : (∏ i ∈ s ∪ t, a i)^2 = ∏ i ∈ s ∪ t, a i * b i := by
    rw [prod_div_distrib, div_eq_one] at reciprocity
    rw [prod_mul_distrib, ← reciprocity, pow_two]
  rw [div_pow, he, prod_union disj, prod_congr (rfl : t = t) outside, ← prod_pow,
    mul_div_cancel_right]

theorem transport_square {D : Type*} [CommGroup D]
    (f : C →* D) (a b w : C) (h : a*b = w^2) :
    f a * f b = (f w)^2 := by
  rw [← map_mul, h, map_pow]

end QV.Dyadic
