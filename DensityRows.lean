import DensityChoice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite row counting with a common dyadic product lower bound.
All tolerances have been included in the real exponents. -/
noncomputable section
open Real Finset
namespace QV.Density

variable {ι : Type*} {s : Finset ι} {M S : ι → ℝ} {k : ℕ}
variable {A B E R F : ℝ}

theorem split_bound {m l : ℝ} (hl : 0 ≤ l)
    (hp : exp E ≤ m*l)
    (hc : k*A+B - 2*k*E ≤ ((k:ℝ)+1)*R) :
    1 ≤ m^2 * exp (R-A) + l^(2*k) * exp (R-B) := by
  by_cases h : exp ((A-R)/2) ≤ m
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      1 = exp ((A-R)/2)^2 * exp (R-A) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
        rw [show 2 * ((A-R)/2) + (R-A) = 0 by ring, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h 2) (by positivity)
  have hx : exp (E - (A-R)/2) ≤ l := by
    rw [Real.exp_sub, div_le_iff₀ (exp_pos _), mul_comm]
    exact hp.trans (mul_le_mul_of_nonneg_right (le_of_not_ge h) hl)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    1 ≤ exp (E - (A-R)/2)^(2*k) * exp (R-B) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
      push_cast
      nlinarith only [hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hx _) (by positivity)

theorem count (hl : ∀ i ∈ s, 0 ≤ S i)
    (hp : ∀ i ∈ s, exp E ≤ M i*S i)
    (hM : ∑ i ∈ s, (M i)^2 ≤ exp A)
    (hS : ∑ i ∈ s, (S i)^(2*k) ≤ exp B)
    (hc : k*A+B - 2*k*E ≤ ((k:ℝ)+1)*R) :
    (s.card : ℝ) ≤ 2 * exp R := by
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ s, (M i ^ 2 * exp (R-A) + S i ^ (2*k) * exp (R-B)) :=
      sum_le_sum (fun i hi => split_bound (hl i hi) (hp i hi) hc)
    _ ≤ exp A * exp (R-A) + exp B * exp (R-B) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hM (by positivity))
        (mul_le_mul_of_nonneg_right hS (by positivity))
    _ = 2 * exp R := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem count_plain (hm : ∀ i ∈ s, 0 ≤ M i)
    (hp : ∀ i ∈ s, exp E ≤ M i*S i)
    (hM : ∑ i ∈ s, (M i)^2 ≤ exp A)
    (hS : ∀ i ∈ s, S i ≤ exp F)
    (hc : A-2*E+2*F ≤ R) : (s.card : ℝ) ≤ 2 * exp R := by
  have hv (i : ι) (hi : i ∈ s) : exp (E-F) ≤ M i := by
    rw [Real.exp_sub, div_le_iff₀ (exp_pos _)]
    exact (hp i hi).trans (mul_le_mul_of_nonneg_left (hS i hi) (hm i hi))
  have he : (s.card : ℝ) * exp (E-F)^2 ≤ exp A := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum (fun i hi => pow_le_pow_left₀ (exp_pos _).le (hv i hi) 2)).trans hM
  apply le_trans ((le_div_iff₀ (by positivity)).mpr he)
  rw [← Real.exp_nat_mul, ← Real.exp_sub]
  push_cast
  exact (Real.exp_le_exp.mpr (by linarith : A - 2 * (E-F) ≤ R)).trans
    (by linarith [exp_pos R])

end QV.Density
