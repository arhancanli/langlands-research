import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.OrbitClass

/-- With absolute trace one, the determinant specifies the signed trace
of an odd-dimensional involution. The r induced pairs have determinant -1. -/
theorem odd_trace (r u v : ℕ) (e : ℤ)
    (hd : u + v = 2 * r + 1) (ht : u = v+1 ∨ v = u+1)
    (he : (-1 : ℤ)^v = (-1 : ℤ)^r * e) : (u : ℤ) - v = e := by
  have hn : (-1 : ℤ)^r ≠ 0 := pow_ne_zero _ (by decide)
  rcases ht with h|h
  · have hv : v = r := by omega
    rw [hv] at he
    have ee : e = 1 := mul_left_cancel₀ hn (by rw [← he,mul_one])
    omega
  · have hv : v = r+1 := by omega
    rw [hv,pow_succ] at he
    have ee : (-1 : ℤ) = e := mul_left_cancel₀ hn he
    omega

theorem repeated_signs_unique {u v a b : ℕ} (h0 : u+v=a+b)
    (h1 : (u : ℤ)-v=(a : ℤ)-b) : u = a ∧ v = b := by omega

/-- Restriction to the complex Weil group retains the total multiplicity
of the two extensions of a conjugation-fixed character. -/
theorem sign_recovery (total : ℕ) (trace : ℤ) (u v : ℕ)
    (h0 : u+v=total) (h1 : (u : ℤ)-v=trace) :
    (total : ℤ) + trace = 2*u ∧ (total : ℤ) - trace = 2*v := by omega

theorem real_tensor (u v a b : ℕ) :
    ((u*a+v*b : ℕ) : ℤ) - (u*b+v*a : ℕ) = ((u : ℤ)-v)*((a : ℤ)-b) := by
  push_cast
  ring

theorem complex_pair_zero (r : ℕ) (u v : ℕ) :
    ((u+r : ℕ) : ℤ) - (v+r : ℕ) = (u : ℤ)-v := by omega

theorem signed_rank_sum {J : Type*} [Fintype J] (m : J → ℤ) (u v : J → ℕ) :
    ∑ j, m j * ((u j : ℤ) - (v j : ℤ)) =
      (∑ j, m j * u j) - (∑ j, m j * v j) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end QV.OrbitClass
