import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-! Recover a character at the first power using characters at high powers.
The formulas work in the Laurent ring, not only at a closed point. -/
noncomputable section
namespace QV.Principal
open Polynomial Finset

variable {R I : Type*} [CommRing R]

def reciprocal (s : Finset I) (x : I → Rˣ) (N : ℕ) : R[X] :=
  ∏ i ∈ s, (1 - C (↑((x i ^ N)⁻¹) : R) * X)

def powers (s : Finset I) (x : I → Rˣ) (m : ℕ) : R :=
  ∑ i ∈ s, (x i : R) ^ m

theorem reciprocal_const (s : Finset I) (x : I → Rˣ) (N : ℕ) :
    (reciprocal s x N).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, reciprocal, eval_prod]
  simp

theorem reciprocal_root (s : Finset I) (x : I → Rˣ) (N : ℕ)
    {i : I} (hi : i ∈ s) :
    eval ((x i : R) ^ N) (reciprocal s x N) = 0 := by
  rw [reciprocal, eval_prod]
  apply prod_eq_zero hi
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← Units.val_pow_eq_pow_val,
    Units.inv_mul, sub_self]

theorem trace_recurrence (s : Finset I) (x : I → Rˣ) (N : ℕ) (P : R[X])
    (hP : ∀ i ∈ s, eval ((x i : R) ^ N) P = 0) :
    ∑ j ∈ range (P.natDegree+1), P.coeff j * powers s x (1+N*j) = 0 := by
  simp only [powers, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have h := hP i hi
  rw [eval_eq_sum_range] at h
  simp only [pow_add, pow_one, pow_mul, mul_left_comm (P.coeff _) (x i : R)]
  rw [← mul_sum, h, mul_zero]

theorem recover_first (s : Finset I) (x : I → Rˣ) (N : ℕ) :
    let P := reciprocal s x N
    powers s x 1 = -∑ j ∈ range P.natDegree,
      P.coeff (j+1) * powers s x (1+N*(j+1)) := by
  have h := trace_recurrence s x N (reciprocal s x N)
    (fun _ hi => reciprocal_root s x N hi)
  rw [sum_range_succ', reciprocal_const, Nat.mul_zero, Nat.add_zero, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Given coefficients of the dual characteristic polynomial at degree N
and all power characters above N, the degree-one character lies in the ring. -/
theorem high_degree_subring (B : Subring R) (s : Finset I) (x : I → Rˣ)
    (N : ℕ) (hp : ∀ j, (reciprocal s x N).coeff j ∈ B)
    (ht : ∀ m > N, powers s x m ∈ B) :
    powers s x 1 ∈ B := by
  have he := recover_first s x N
  dsimp only at he
  rw [he]
  apply B.neg_mem
  apply B.sum_mem
  intro j _
  apply B.mul_mem (hp _)
  apply ht
  rw [Nat.mul_succ]
  omega

end QV.Principal
