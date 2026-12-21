import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Ring

/-! Normalized finite frequencies for the lower translations.
 The negative sign in the second frequency is part of the operator formula. -/
noncomputable section
open Finset ZMod AddChar
namespace QV.OrbitFrame
variable {P : ℕ} [NeZero P] {R : Type*} [Ring R] [Algebra ℂ R]

def coeff (A : ZMod P → R) (k : ZMod P) :=
  (P:ℂ)⁻¹ • ∑ i, stdAddChar (i*k) • A i

theorem as_invDFT (A : ZMod P → R) (k : ZMod P) : coeff A k = 𝓕⁻ A k :=
  (invDFT_apply A k).symm

theorem invert (A : ZMod P → R) (i : ZMod P) :
    ∑ k, stdAddChar (-(k*i)) • coeff A k = A i := by
  simp only [as_invDFT]
  exact congrFun (dft.apply_symm_apply A) i

theorem frequency_product (A B : ZMod P → R) (k l : ZMod P) :
    coeff A k * coeff B (-l) =
      ((P:ℂ)⁻¹ * (P:ℂ)⁻¹) • ∑ i, ∑ j, stdAddChar (i*k-j*l) • (A i * B j) := by
  simp only [coeff, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, smul_smul,
    sub_eq_add_neg, mul_neg, map_add_eq_mul, smul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem orthogonal (t : ZMod P) :
    ∑ i, stdAddChar (t*i) = if t = 0 then (P : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P h)

theorem diagonal_sum (A B : ZMod P → R) :
    ∑ k, coeff A k * coeff B (-k) = (P:ℂ)⁻¹ • ∑ i, A i * B i := by
  simp only [frequency_product, ← sub_mul, ← smul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    enter [2, i]
    rw [sum_comm]
  simp only [← sum_smul, orthogonal, sub_eq_zero, ite_smul, zero_smul, sum_ite_eq,
    mem_univ, ite_true, ← smul_sum, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (NeZero.ne (P:ℂ)), mul_one]

theorem identity_sum {A B : ZMod P → R} (h : ∀ i, A i * B i = 1) :
    ∑ k, coeff A k * coeff B (-k) = 1 := by
  rw [diagonal_sum]
  simp only [h, sum_const, card_univ, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (NeZero.ne (P:ℂ)), one_smul]

theorem covariance (A : ZMod P → R) (g : R)
    (h : ∀ i, g * A i = A (i-1) * g) (k : ZMod P) :
    g * coeff A k = stdAddChar k • (coeff A k * g) := by
  simp only [coeff, mul_smul_comm, mul_sum, h, smul_mul_assoc, sum_mul]
  rw [smul_comm (stdAddChar k)]
  congr 1
  rw [smul_sum]
  exact Fintype.sum_equiv (Equiv.subRight (1:ZMod P)) _ _ fun i => by
    rw [Equiv.subRight_apply, smul_smul, ← map_add_eq_mul]
    congr 2
    ring

theorem pair_covariance (A B : ZMod P → R) (g : R)
    (ha : ∀ i, g * A i = A (i-1) * g) (hb : ∀ i, g * B i = B (i-1) * g)
    (k l : ZMod P) :
    g * (coeff A k * coeff B (-l)) =
      stdAddChar (k-l) • (coeff A k * coeff B (-l) * g) := by
  rw [← mul_assoc, covariance A g ha k, smul_mul_assoc, mul_assoc, covariance B g hb,
    mul_smul_comm, smul_smul, ← map_add_eq_mul, ← mul_assoc, sub_eq_add_neg]


variable [StarRing R] [StarModule ℂ R]

theorem adjoint (A : ZMod P → R) (k : ZMod P) :
    star (coeff A k) = coeff (fun i => star (A i)) (-k) := by
  simp only [coeff, star_smul, star_sum, mul_neg, map_neg_eq_conj]
  simp

theorem tight {A : ZMod P → R} (h : ∀ i, A i * star (A i) = 1) :
    ∑ k, coeff A k * star (coeff A k) = 1 := by
  simp only [adjoint]
  exact identity_sum h

end QV.OrbitFrame
