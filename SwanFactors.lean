import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring

/-! Rigidity of the Euler polynomial, including a possible monomial.
    The coefficient proof avoids analytic continuation and root enumeration. -/

namespace QV.Swan

open Polynomial Finset

variable {K : Type*} [Field K]

theorem first_product (D Q : K[X]) {k : ℕ}
    (h : ∀ j < k, D.coeff j = 0) :
    (D * Q).coeff k = D.coeff k * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => D.coeff j * Q.coeff l), sum_range_succ, Nat.sub_self]
  rw [sum_eq_zero (fun j hj => by rw [h j (mem_range.mp hj), zero_mul]), zero_add]

theorem scaled_rigidity (P Q : K[X]) (q : K) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1)
    (hp : P.coeff 0 = 1) (hu : Q.coeff 0 = 1)
    (e : P * Q.comp (C q * X) = Q * P.comp (C q * X)) :
    P = Q := by
  let D := P - Q
  have hcross : D * Q.comp (C q * X) = D.comp (C q * X) * Q := by
    dsimp [D]
    rw [sub_comp, sub_mul, e]
    ring
  suffices h : ∀ k, D.coeff k = 0 from
    sub_eq_zero.mp (Polynomial.ext fun k => (h k).trans (coeff_zero _).symm)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk, D, hp, hu]
    have ih' : ∀ j < k, (D.comp (C q * X)).coeff j = 0 := by
      intro j hj
      simp [ih j hj]
    have he := congrArg (fun R : K[X] => R.coeff k) hcross
    rw [first_product _ _ ih, first_product _ _ ih'] at he
    simp only [comp_C_mul_X_coeff, hu, pow_zero, mul_one] at he
    by_contra hne
    apply hq k hk
    exact mul_left_cancel₀ hne (he.symm.trans (mul_one _).symm)


theorem base_separation (P Q : K[X]) (hp : P.coeff 0 ≠ 0) (hu : Q.coeff 0 ≠ 0)
    (a b : ℕ) (h : P * X^a = Q * X^b) : a = b ∧ P = Q := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ b =>
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      exact False.elim (hp (by rw [h, coeff_mul_X_zero]))
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      exact False.elim (hu (by rw [← h, coeff_mul_X_zero]))
    | succ b =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      obtain ⟨h₁, h₂⟩ := ih b (mul_right_cancel₀ X_ne_zero h)
      exact ⟨congrArg Nat.succ h₁, h₂⟩

theorem gamma_rigidity (P Q : K[X]) (q : K) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1)
    (hp : P.coeff 0 = 1) (hu : Q.coeff 0 = 1)
    (a b : ℕ) {c : K} (hc : c ≠ 0)
    (h : (P * Q.comp (C q * X)) * X^a = (C c * (Q * P.comp (C q * X))) * X^b) :
    a = b ∧ c = 1 ∧ P = Q := by
  obtain ⟨e, h⟩ := base_separation _ _ (by simp [hp, hu]) (by simp [hp, hu, hc]) a b h
  have ec : c = 1 := by
    have hh := congrArg (fun R : K[X] => R.coeff 0) h
    simpa [hp, hu] using hh.symm
  refine ⟨e, ec, scaled_rigidity _ _ q hq hp hu ?_⟩
  simpa [ec] using h

end QV.Swan
