import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Frobenius

noncomputable section
namespace QV.Equalize

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem fixed_in_ideal (x : R) (n : ℕ) (hn : 0 < n)
    (mem : x ∈ maximalIdeal R) (pow : x ^ (n+1) = x) : x = 0 := by
  have m := (maximalIdeal R).pow_mem_of_mem mem n hn
  have h : IsUnit (1-x^n) := (isUnit_or_isUnit_one_sub_self (x^n)).resolve_left m
  apply h.mul_right_eq_zero.mp
  rw [sub_mul, one_mul, ← pow_succ, pow, sub_self]

theorem determined_by_residue (x y : R) (n : ℕ) (hn : 0 < n)
    (eq : residue R x = residue R y)
    (fixed : (x-y)^(n+1) = x-y) : x = y := by
  apply sub_eq_zero.mp
  apply fixed_in_ideal (x-y) n hn _ fixed
  rw [← residue_eq_zero_iff, map_sub, eq, sub_self]

/-- Any two elements fixed by a common positive Frobenius power
and with the same residue are equal, even on a reducible local ring. -/
theorem fixed_unique (p a : ℕ) [Fact p.Prime] [CharP R p]
    (x y : R) (eq : residue R x = residue R y) (large : 1 < p^a)
    (fx : x ^ (p^a) = x) (fy : y ^ (p^a) = y) : x = y := by
  have h : (x-y)^(p^a) = x-y := by
    rw [← iterateFrobenius_def, map_sub, iterateFrobenius_def,
      iterateFrobenius_def, fx, fy]
  apply determined_by_residue x y (p^a-1) (by omega) eq
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ p^a)]

theorem reduce_power_root (p a : ℕ) {k : Type*} [Field k] [Fact p.Prime] [CharP k p]
    (x : k) (h : x ^ (p^a) = 1) : x = 1 := by
  apply sub_eq_zero.mp
  have h0 : (x-1)^(p^a) = 0 := by
    rw [← iterateFrobenius_def, map_sub, map_one, iterateFrobenius_def, h, sub_self]
  exact eq_zero_of_pow_eq_zero h0

end QV.Equalize
