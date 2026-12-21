import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! Infinitesimal recovery of the twist coordinates. Distinct blocks
have coprime characteristic polynomials. A block may have repeated roots. -/
noncomputable section
namespace QV.Cyclic
open Polynomial Finset

variable {K I : Type*} [Field K] [DecidableEq I]

/-- First variation of the product of a finite list of factors. -/
def variation (s : Finset I) (P D : I → K[X]) : K[X] :=
  ∑ i ∈ s, D i * ∏ j ∈ s.erase i, P j

theorem component_divides (s : Finset I) (P D : I → K[X])
    (hz : variation s P D = 0) {i : I} (hi : i ∈ s)
    (hc : ∀ j ∈ s, j ≠ i → IsCoprime (P i) (P j)) :
    P i ∣ D i := by
  let term (j : I) := D j * ∏ k ∈ s.erase j, P k
  have h₁ : P i ∣ ∑ j ∈ s.erase i, term j := by
    apply Finset.dvd_sum
    intro j hj
    have hm := mem_erase.mp hj
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem P (mem_erase.mpr ⟨Ne.symm hm.1, hi⟩)) _
  have h₂ : P i ∣ term i := by
    rw [← dvd_add_right h₁, sum_erase_add s term hi]
    change P i ∣ variation s P D
    rw [hz]
    exact dvd_zero _
  apply IsCoprime.dvd_of_dvd_mul_right _ h₂
  exact IsCoprime.prod_right (fun j hj => hc _ (mem_erase.mp hj).2 (mem_erase.mp hj).1)

theorem recover_factors (s : Finset I) (P D : I → K[X])
    (hz : variation s P D = 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → IsCoprime (P i) (P j))
    (hd : ∀ i ∈ s, (D i).degree < (P i).degree) :
    ∀ i ∈ s, D i = 0 := by
  intro i hi
  exact eq_zero_of_dvd_of_degree_lt (component_divides s P D hz hi (hc i hi)) (hd i hi)

/-- For the logarithmic velocity b of a common eigenvalue multiplier,
the characteristic polynomial varies by b times (rank P - X P'). -/
def twist (P : K[X]) (b : K) : K[X] :=
  C b * (C (P.natDegree : K) * P - X * derivative P)

theorem twist_coeff (P : K[X]) (b : K) (j : ℕ) :
    (twist P b).coeff j = b * ((P.natDegree : K) - j) * P.coeff j := by
  cases j with
  | zero =>
    rw [twist, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero, Nat.cast_zero]
    ring
  | succ k =>
    rw [twist, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_derivative, Nat.cast_succ]
    ring

theorem twist_degree (P : K[X]) (hp : P ≠ 0) (b : K) :
    (twist P b).degree < P.degree := by
  rw [degree_eq_natDegree hp, degree_lt_iff_coeff_zero]
  intro j hj
  rw [twist_coeff]
  rcases hj.eq_or_lt with he | hl
  · simp [he]
  · rw [coeff_eq_zero_of_natDegree_lt hl, mul_zero]

theorem twist_injective [CharZero K] (P : K[X])
    (hc : P.coeff 0 ≠ 0) (hd : P.natDegree ≠ 0)
    (b : K) (hz : twist P b = 0) : b = 0 := by
  have h := twist_coeff P b 0
  rw [hz, coeff_zero, Nat.cast_zero, sub_zero, eq_comm] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)).resolve_right
    (Nat.cast_ne_zero.mpr hd)

/-- One place of positive degree detects every logarithmic tangent of
the twist torus, even on the partial diagonals inside individual blocks. -/
theorem separated_tangent [CharZero K] (s : Finset I) (P : I → K[X])
    (hc : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → IsCoprime (P i) (P j))
    (hd : ∀ i ∈ s, (P i).natDegree ≠ 0)
    (hp : ∀ i ∈ s, (P i).coeff 0 ≠ 0)
    (m : ℕ) (hm : m ≠ 0) (v : I → K)
    (hz : variation s P (fun i => twist (P i) (m * v i)) = 0) :
    ∀ i ∈ s, v i = 0 := by
  have he := recover_factors s P _ hz hc (by
    intro i hi
    exact twist_degree (P i) (by intro h; exact hp i hi (by simp [h])) _)
  intro i hi
  have e := twist_injective (P i) (hp i hi) (hd i hi) _ (he i hi)
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm)

end QV.Cyclic
