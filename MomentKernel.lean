import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Binomial smoothing of P_{j+1}/(j+1), with both parities.
The complex exponent s has real part zero and equals -i y in the paper. -/
noncomputable section
open Finset Complex MeasureTheory Set
open scoped Interval

namespace QV.Moment

def kernel (s : ℂ) (n : ℕ) (x : ℝ) := (x:ℂ)^s * (1-(x:ℂ))^n

def moment (s : ℂ) (n : ℕ) := ∫ x in (0:ℝ)..1, kernel s n x

def weight (a t : ℝ) (n j : ℕ) : ℂ :=
  a * ((t:ℂ)*a)^j * (1-(a:ℂ))^(n-j) * n.choose j

def avg (s : ℂ) (a t : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1), weight a t n j * moment s j

variable {s : ℂ} {a : ℝ}

theorem kernel_int (hs : s.re = 0) (n : ℕ) (u v : ℝ) :
    IntervalIntegrable (kernel s n) volume u v := by
  apply IntervalIntegrable.mul_continuousOn
  · apply intervalIntegral.intervalIntegrable_cpow'
    rw [hs]; norm_num
  · exact (show Continuous (fun x : ℝ => (1-(x:ℂ))^n) by fun_prop).continuousOn

theorem moment_formula (hs : s.re = 0) (n : ℕ) :
    moment s n = n.factorial / ∏ j ∈ range (n+1), (s+1+j) := by
  have hh : 0 < (s+1).re := by simp [hs]
  rw [← betaIntegral_eval_nat_add_one_right hh n, betaIntegral]
  simp only [add_sub_cancel_right, cpow_natCast, moment, kernel]

theorem moment_ne (hs : s.re = 0) (n : ℕ) : moment s n ≠ 0 := by
  rw [moment_formula hs]
  apply div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  apply prod_ne_zero_iff.mpr
  intro j _
  have : 0 < (s+1+(j:ℂ)).re := by simp [hs]; positivity
  intro h
  rw [h,zero_re] at this
  exact lt_irrefl _ this

theorem mean_integral (hs : s.re = 0) (a t : ℝ) (n : ℕ) :
    avg s a t n = a * ∫ x in (0:ℝ)..1,
      (x:ℂ)^s * (((t:ℂ)*a)*(1-(x:ℂ))+(1-(a:ℂ)))^n := by
  unfold avg moment
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum
    (f := fun j x => weight a t n j * kernel s j x)
    (fun j _ => (kernel_int hs j 0 1).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [add_pow, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold weight kernel
  simp only [mul_pow]
  ring

theorem phase_norm (hs : s.re = 0) (ha : 0 < a) : ‖(a:ℂ)^s‖ = 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos ha, hs, Real.rpow_zero]

theorem scaled (hs : s.re = 0) (ha : 0 < a) (n : ℕ) :
    (a:ℂ)^s * avg s a 1 n = ∫ x in (0:ℝ)..a, kernel s n x := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=1) (kernel s n) a
  rw [mul_zero, mul_one, real_smul] at he
  rw [← he, mean_integral hs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  unfold kernel
  dsimp only
  rw [ofReal_mul, mul_cpow_ofReal_nonneg ha.le hx.1, ofReal_one, one_mul]
  rw [show (a:ℂ)*(1-x)+(1-a) = 1-a*x by ring]
  ring

theorem truncation (hs : s.re = 0) (ha : 0 < a) (hb : a ≤ 1) (n : ℕ) :
    ‖(a:ℂ)^s * avg s a 1 n - moment s n‖ ≤ (1-a)^(n+1) := by
  rw [scaled hs ha, moment, norm_sub_rev]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (kernel_int hs n 0 a) (kernel_int hs n a 1)
  rw [← he, add_sub_cancel_left, pow_succ]
  conv_rhs => arg 2; rw [← abs_of_nonneg (sub_nonneg.mpr hb)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hb] at hx
  rw [kernel, norm_mul, phase_norm hs (ha.trans hx.1), one_mul, norm_pow,
     ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) n

theorem alternating (hs : s.re = 0) (ha : 0 < a) (hb : a ≤ 1)
    {ρ : ℝ} (h1 : 1-a ≤ ρ) (h2 : 2*a-1 ≤ ρ) (n : ℕ) :
    ‖avg s a (-1) n‖ ≤ ρ^n := by
  have hp : 0 ≤ ρ := by linarith
  rw [mean_integral hs, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [one_mul]
  have he : ρ^n = ρ^n * |(1:ℝ)-0| := by simp
  rw [he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  rw [norm_mul, phase_norm hs hx.1, one_mul, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hid : ((-1:ℝ):ℂ)*a*(1-(x:ℂ))+(1-(a:ℂ)) = ((1-2*a+a*x:ℝ):ℂ) := by
    push_cast
    ring
  rw [hid, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [hx.1,hx.2]

end QV.Moment
