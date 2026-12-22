import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.GroupTheory.OrderOfElement

noncomputable section
namespace QV.Sieve

/-! Fixed-point factors in changing the ground field. At an unramified
prime with Frobenius of order f in a Galois extension of degree d, a
power k contributes the factor d when f divides k, and zero otherwise. -/
open Finset
def fixed (d f k : ℕ) : ℝ := if f ∣ k then (d : ℝ) else 0

theorem range_fixed (d f k : ℕ) : 0 ≤ fixed d f k ∧ fixed d f k ≤ d := by
  unfold fixed
  split <;> simp

theorem fixed_sq (d f k : ℕ) :
    fixed d f k * fixed d f k = d * fixed d f k := by
  unfold fixed
  split <;> simp

theorem fixed_product (d e f g k : ℕ) :
    fixed d f k * fixed e g k = fixed (d*e) (Nat.lcm f g) k := by
  unfold fixed
  by_cases h : f ∣ k <;> by_cases j : g ∣ k <;>
    simp [Nat.lcm_dvd_iff, h, j]

theorem collapse (r f m : ℕ) (hf : f ≠ 0) (x : ℝ) :
    fixed (r*f) f (f*m) * x / ((f*m : ℕ) : ℝ) = r * x / m := by
  simp only [fixed, dvd_mul_right, ite_true, Nat.cast_mul]
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf
  rw [mul_comm (r : ℝ), mul_assoc]
  exact mul_div_mul_left _ _ hf'

theorem pull_bound (d f k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    fixed d f k * a ≤ d * a :=
  mul_le_mul_of_nonneg_right (range_fixed d f k).2 ha

theorem quotient_regular {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) (k : ℕ) :
    (∑ x : G, if g ^ k * x = x then (1 : ℝ) else 0) =
      fixed (Fintype.card G) (orderOf g) k := by
  classical
  have he (x : G) : g ^ k * x = x ↔ orderOf g ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      exact mul_right_cancel (h.trans (one_mul x).symm)
    · intro h
      rw [h, one_mul]
  by_cases h : orderOf g ∣ k <;> simp [fixed, he, h]

theorem test_variance {d : ℝ} (hd : 1 ≤ d) :
    0 ≤ d⁻¹ ∧ d⁻¹ * (d - 1) ≤ 1 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  constructor
  · exact inv_nonneg.mpr hp.le
  · rw [mul_sub, inv_mul_cancel₀ hp.ne', mul_one]
    exact sub_le_self _ (inv_nonneg.mpr hp.le)

theorem sum_bound {I : Type*} (s : Finset I) (deg : ℕ)
    (f k : I → ℕ) (x : I → ℝ) (hn : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, fixed deg (f i) (k i) * x i ≤ deg * ∑ i ∈ s, x i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => pull_bound _ _ _ _ (hn i hi)

theorem joint_variance {D μ : ℝ} (hn : 0 ≤ μ) (hb : μ ≤ D) :
    μ * μ ≤ D * μ := mul_le_mul_of_nonneg_right hb hn

end QV.Sieve
