import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

/-! Conductor exponents and the determinant of the normalizing
diagonal, in arbitrary commutative groups. -/
namespace QV.Packets
open Finset

def triangular (m : ℕ) := ∑ i ∈ range m, i
theorem twice_triangular (m : ℕ) : triangular m * 2 = m * (m-1) :=
  sum_range_id_mul_two m

theorem triangular_odd (k : ℕ) : triangular (2*k+1) = (2*k+1)*k := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [twice_triangular,Nat.add_sub_cancel]
  ring

theorem triangular_even (k : ℕ) : triangular (2*k) = k*(2*k-1) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [twice_triangular]
  ring

variable {A : Type*} [CommGroup A]

theorem determinant_diagonal (a : A) (m : ℕ) :
    ∏ i ∈ range m, a^i = a ^ triangular m := by
  rw [triangular, Finset.prod_pow_eq_pow_sum]

theorem odd_cancel (a : A) (k d : ℕ) (ha : a^(2*k+1) = 1) :
    (a ^ triangular (2*k+1)) ^ d = 1 := by
  rw [triangular_odd,pow_mul,ha,one_pow,one_pow]

/-- The quadratic test is on powers of the chosen character, evaluated
on a fixed divisor. It is needed only for an even rank. -/
theorem global_cancel (a : A) (m d : ℕ) (ha : a^m = 1)
    (quad : ∀ k : ℕ, m = 2*k → a^k = 1) :
    (a ^ triangular m) ^ d = 1 := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k,hk⟩ := he
    rw [← two_mul] at hk
    have h := quad k hk
    rw [hk,triangular_even,pow_mul,h,one_pow,one_pow]
  · obtain ⟨k,hk⟩ := ho
    subst m
    exact odd_cancel a k d ha

theorem product_cancel {ι : Type*} (s : Finset ι) (c : ι → A) (m d : ℕ)
    (ha : (∏ v ∈ s, c v)^m = 1)
    (quad : ∀ k : ℕ, m = 2*k → (∏ v ∈ s, c v)^k = 1) :
    (∏ v ∈ s, ((∏ i ∈ range m, (c v)^i)^d)) = 1 := by
  simp_rw [determinant_diagonal]
  rw [Finset.prod_pow, Finset.prod_pow]
  exact global_cancel _ m d ha quad

end QV.Packets
