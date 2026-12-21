import SwanFactors
import SwanDirichlet
import SwanLabels

/-! Separate the scalar and all local data from the cleared equations.
At each rational prime P and Q encode the Euler polynomials at all
places over it, in the variable p^(-s). -/

noncomputable section
namespace QV.Swan
open Polynomial Finset

variable {ι K : Type*} [Field K]

def block (z : K) (P Q : K[X]) (a : ℕ) :=
  (P * Q.comp (C z * X)) * X^a

theorem block_nonzero (z : K) {P Q : K[X]} (hp : P.coeff 0 = 1) (hq : Q.coeff 0 = 1)
    (a : ℕ) : block z P Q a ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ X_ne_zero)
  intro e
  have h := congrArg (fun T : K[X] => T.coeff 0) e
  simp [hp,hq] at h

variable [Fintype ι]

def equation (p : ι → ℕ) (P Q : ι → K[X]) (x y : ι → ℕ) (c : K) : Prop :=
  ∀ n : ℕ, (∏ i, (block (p i : K) (P i) (Q i) (x i)).eval ((p i : K)^n)) =
    c * ∏ i, (block (p i : K) (Q i) (P i) (y i)).eval ((p i : K)^n)

variable [CharZero K]

theorem prime_pow_ne (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) :
    (p : K)^k ≠ 1 := by
  rw [← Nat.cast_pow, Ne, Nat.cast_eq_one]
  exact (Nat.one_lt_pow hk hp.one_lt).ne'

theorem separate_equation (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (P Q : ι → K[X]) (hu : ∀ i, (P i).coeff 0 = 1) (hv : ∀ i, (Q i).coeff 0 = 1)
    (x y : ι → ℕ) {c : K} (hc : c ≠ 0)
    (he : equation p P Q x y c) : x = y ∧ P = Q ∧ c = 1 := by
  let A := fun i => block (p i : K) (P i) (Q i) (x i)
  let B := fun i => block (p i : K) (Q i) (P i) (y i)
  have hn : ∀ i, A i ≠ 0 := fun i => block_nonzero _ (hu i) (hv i) _
  have hm : ∀ i, B i ≠ 0 := fun i => block_nonzero _ (hv i) (hu i) _
  have e : ∀ i, x i = y i ∧ P i = Q i := by
    intro i
    obtain ⟨u,h₁,h₂⟩ := individual_factor p hp hi A B hc hn hm he i
    unfold A B block at h₂
    rw [← mul_assoc (C u)] at h₂
    obtain ⟨hx,_,heq⟩ := gamma_rigidity _ _ _ (prime_pow_ne _ (hp i)) (hu i) (hv i) _ _ h₁ h₂
    exact ⟨hx,heq⟩
  have hEq : x = y := funext fun i => (e i).1
  have hPQ : P = Q := funext fun i => (e i).2
  refine ⟨hEq, hPQ, ?_⟩
  have eq : A = B := by unfold A B; rw [hEq,hPQ]
  have h : ∀ z : ι → K, (∏ i, (A i).eval (z i)) = c * ∏ i, (A i).eval (z i) := by
    have hh := vary_primes p hp hi A B c he
    rwa [← eq] at hh
  let _ : Infinite K := Infinite.of_injective (fun m : ℕ => (m : K)) Nat.cast_injective
  have hpt : ∀ i, ∃ z, (A i).eval z ≠ 0 := by
    intro i
    by_contra! hf
    exact hn i <| Polynomial.funext fun z => by rw [hf, eval_zero]
  choose z hz using hpt
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => hz i) ((h z).symm.trans (one_mul _).symm)

end QV.Swan
