import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Exact independence of finite Euler products at distinct rational primes.
Integer samples are taken after clearing all denominators. -/

noncomputable section
namespace QV.Swan
open Finset

variable {ι K : Type*} [Field K] [CharZero K] (p : ι → ℕ)

def indexN (e : ι →₀ ℕ) := ∏ i ∈ e.support, p i ^ e i

theorem index_exp (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (e : ι →₀ ℕ) (i : ι) : (indexN p e).factorization (p i) = e i := by
  classical
  unfold indexN
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero),
    Finsupp.finsetSum_apply, sum_eq_single i]
  · rw [(hp i).factorization_pow, Finsupp.single_eq_same]
  · intro j _ hj
    rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne (hi.ne hj.symm)]
  · intro h
    rw [(hp i).factorization_pow, Finsupp.single_eq_same]
    exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)

theorem index_injective (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) :
    Function.Injective (indexN p) := by
  intro e f h
  ext i
  rw [← index_exp p hp hi e i, h, index_exp p hp hi]

omit [CharZero K] in
theorem prime_evaluation (e : ι →₀ ℕ) (n : Multiplicative ℕ) :
    (powersHom K (indexN p e : K)) n =
      ∏ i ∈ e.support, ((p i : K) ^ n.toAdd) ^ e i := by
  change (indexN p e : K)^n.toAdd = _
  unfold indexN
  rw [Nat.cast_prod, ← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem dirichlet_zero (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (P : MvPolynomial ι K)
    (he : ∀ n : ℕ, MvPolynomial.eval (fun i => (p i : K)^n) P = 0) :
    P = 0 := by
  let F := fun e : ι →₀ ℕ => powersHom K (indexN p e : K)
  have hinj : Function.Injective F := fun _ _ h =>
    index_injective p hp hi (Nat.cast_injective (R := K) ((powersHom K).injective h))
  have hlin := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp F hinj
  have hz : ∑ e ∈ P.support, P.coeff e • (F e : Multiplicative ℕ → K) = 0 := by
    ext n
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, F, prime_evaluation]
    exact (MvPolynomial.eval_eq _ _).symm.trans (he n.toAdd)
  have hzero := linearIndependent_iff'.mp hlin P.support P.coeff hz
  rw [P.as_sum]
  exact sum_eq_zero fun i h => by rw [hzero i h, map_zero]

theorem dirichlet_equal (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (P Q : MvPolynomial ι K)
    (he : ∀ n : ℕ, MvPolynomial.eval (fun i => (p i : K)^n) P =
                   MvPolynomial.eval (fun i => (p i : K)^n) Q) :
    P = Q := by
  exact sub_eq_zero.mp (dirichlet_zero p hp hi _ fun n => by rw [map_sub, he n, sub_self])


open Polynomial

def liftFactor (i : ι) (P : K[X]) : MvPolynomial ι K :=
  P.eval₂ MvPolynomial.C (MvPolynomial.X i)

omit [CharZero K] in
theorem eval_lift (x : ι → K) (i : ι) (P : K[X]) :
    MvPolynomial.eval x (liftFactor i P) = P.eval (x i) := by
  unfold liftFactor
  rw [hom_eval₂, MvPolynomial.eval_X]
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by
    ext a
    exact MvPolynomial.eval_C a
  rw [he]
  rfl

variable [Fintype ι]

theorem vary_primes (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (A B : ι → K[X]) (c : K)
    (h : ∀ n : ℕ, (∏ i, (A i).eval ((p i : K)^n)) =
      c * ∏ i, (B i).eval ((p i : K)^n)) :
    ∀ x : ι → K, (∏ i, (A i).eval (x i)) = c * ∏ i, (B i).eval (x i) := by
  have eq : (∏ i, liftFactor i (A i)) = MvPolynomial.C c * ∏ i, liftFactor i (B i) := by
    apply dirichlet_equal p hp hi
    intro n
    simpa only [MvPolynomial.eval_prod, eval_lift, map_mul, MvPolynomial.eval_C] using! h n
  intro x
  have e := congrArg (MvPolynomial.eval x) eq
  simpa only [MvPolynomial.eval_prod, eval_lift, map_mul, MvPolynomial.eval_C] using e

omit [CharZero K] in
theorem slice_product [DecidableEq ι] (A : ι → K[X]) (i : ι) (x : ι → K) (y : K) :
    (∏ j, (A j).eval (Function.update x i y j)) =
      (A i).eval y * ∏ j ∈ univ.erase i, (A j).eval (x j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem individual_factor (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (A B : ι → K[X]) {c : K} (hc : c ≠ 0)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (h : ∀ n : ℕ, (∏ i, (A i).eval ((p i : K)^n)) =
      c * ∏ i, (B i).eval ((p i : K)^n)) (i : ι) :
    ∃ u : K, u ≠ 0 ∧ A i = C u * B i := by
  classical
  let _ : Infinite K := Infinite.of_injective (fun m : ℕ => (m : K)) Nat.cast_injective
  have hpt : ∀ j, ∃ x, (A j * B j).eval x ≠ 0 := by
    intro j
    by_contra! hh
    exact (mul_ne_zero (hA j) (hB j)) <| Polynomial.funext fun x => by rw [hh, eval_zero]
  choose x hx using hpt
  let a := ∏ j ∈ univ.erase i, (A j).eval (x j)
  let b := ∏ j ∈ univ.erase i, (B j).eval (x j)
  have ha : a ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    left_ne_zero_of_mul (by rw [← eval_mul]; exact hx j :
      (A j).eval (x j) * (B j).eval (x j) ≠ 0)
  have hb : b ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    right_ne_zero_of_mul (by rw [← eval_mul]; exact hx j :
      (A j).eval (x j) * (B j).eval (x j) ≠ 0)
  refine ⟨c*b/a, div_ne_zero (mul_ne_zero hc hb) ha, Polynomial.funext fun y => ?_⟩
  have hv := vary_primes p hp hi A B c h (Function.update x i y)
  rw [slice_product, slice_product] at hv
  rw [eval_mul, eval_C, div_mul_eq_mul_div, eq_div_iff ha]
  exact hv.trans (by rw [mul_assoc, mul_comm b])

end QV.Swan
