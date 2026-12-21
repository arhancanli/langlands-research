import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp

/-! Conjugation for the Koszul differential with potential, over any rational
algebra. D is contraction plus the fixed potential term. Multiplication by
the moving two-form B is nilpotent. The commutator A is the extra term. -/

namespace QV.Discrete
open IsNilpotent Finset

variable {R : Type*} [Ring R] [Algebra ℚ R] (D B A : R)
    (der : D * B = B * D + A) (ab : A * B = B * A)
include der ab

theorem power_derivative (k : ℕ) :
    D * B^(k+1) = B^(k+1) * D + ((k+1:ℕ) : ℚ) • (B^k*A) := by
  induction k with
  | zero => simpa using der
  | succ k ih =>
    calc
      _ = (D * B^(k+1)) * B := by rw [_root_.pow_succ B (k+1),mul_assoc]
      _ = B^(k+1)*(B*D + A) + ((k+1:ℕ) : ℚ) • (B^(k+1)*A) := by
        rw [ih,add_mul,smul_mul_assoc,mul_assoc,der,mul_assoc,ab,← mul_assoc,← _root_.pow_succ]
      _ = _ := by
        rw [mul_add, ← mul_assoc, ← _root_.pow_succ, add_assoc, Nat.cast_succ (k+1),add_smul,one_smul]
        rw [add_comm (B^(k+1)*A)]

theorem divided_derivative (k : ℕ) :
    D * (((k+1).factorial : ℚ)⁻¹ • (B^(k+1))) -
      ((k+1).factorial : ℚ)⁻¹ • (B^(k+1)) * D =
      ((k.factorial : ℚ)⁻¹ • B^k) * A := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, power_derivative D B A der ab,
    add_sub_cancel_left, smul_smul, smul_mul_assoc]
  congr 1
  have hn : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem exp_derivative (h : IsNilpotent B) :
    D * exp B = exp B * (D + A) := by
  obtain ⟨k,hk⟩ := h
  rw [mul_add, ← sub_eq_iff_eq_add', exp_eq_sum hk]
  have h1 : B^(k+1) = 0 := by rw [_root_.pow_succ,hk,zero_mul]
  conv_lhs =>
    rw [← exp_eq_sum hk,exp_eq_sum h1,mul_sum,sum_mul,← sum_sub_distrib,sum_range_succ']
  rw [sum_mul]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,mul_one,
    one_mul,sub_self,add_zero,divided_derivative D B A der ab]

theorem conjugate (h : IsNilpotent B) :
    exp (-B) * D * exp B = D + A := by
  rw [mul_assoc,exp_derivative D B A der ab h,← mul_assoc,exp_neg_mul_exp_self h,one_mul]

end QV.Discrete
