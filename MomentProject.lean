import MomentKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A continuous logarithmic period isolates a single Fourier frequency.
The low-index truncation for polynomially growing inputs is separate. -/
noncomputable section
open Finset Complex MeasureTheory Set
open scoped Interval
namespace QV.Moment

def freq (L : ℝ) (k : ℤ) : ℂ := -(k:ℂ)*(2*Real.pi*I)/L
def param (L b x : ℝ) := Real.exp (b+L*x)
def spin (k : ℤ) (x : ℝ) := Complex.exp ((k:ℂ)*(2*Real.pi*I)*x)

theorem freq_re (L : ℝ) (k : ℤ) : (freq L k).re = 0 := by
  simp [freq, div_re]

theorem spin_mean (k : ℤ) :
    ∫ x in (0:ℝ)..1, spin k x = if k = 0 then (1:ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [spin, hk]
  have h : (k:ℂ)*(2*Real.pi*I) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) (mul_ne_zero
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  simp only [spin, integral_exp_mul_complex h, hk, ite_false, ofReal_zero,
    ofReal_one, mul_one, mul_zero, Complex.exp_int_mul_two_pi_mul_I, exp_zero, sub_self, zero_div]

theorem split_phase {L : ℝ} (hL : L ≠ 0) (b x : ℝ) (r k : ℤ) :
    (param L b x:ℂ)^freq L r * (param L b x:ℂ)^(-freq L k) =
    Complex.exp ((b:ℂ)*(freq L r-freq L k)) * spin (k-r) x := by
  have hp : 0 < param L b x := Real.exp_pos _
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hp.ne'), cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le]
  unfold param spin freq
  rw [Real.log_exp, ← Complex.exp_add]
  congr 1
  push_cast
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  field_simp [hLc]
  ring

theorem orthogonal {L : ℝ} (hL : L ≠ 0) (b : ℝ) (r k : ℤ) (M : ℂ) :
    (∫ x in (0:ℝ)..1, (param L b x:ℂ)^freq L r *
       ((param L b x:ℂ)^(-freq L k) * M)) =
      if k = r then M else 0 := by
  simp_rw [← mul_assoc, split_phase hL]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, spin_mean]
  by_cases h : k = r <;> simp [h,sub_eq_zero]

def parity (s ε : ℂ) (a : ℝ) (n : ℕ) := avg s a 1 n + ε*avg s a (-1) n

theorem weighted (s ε : ℂ) (a : ℝ) (n : ℕ) :
    parity s ε a n =
     ∑ j ∈ range (n+1), (1+ε*(-1)^j) * weight a 1 n j * moment s j := by
  unfold parity avg
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight, ofReal_neg, ofReal_one, mul_pow]
  ring

theorem parity_bound {s ε : ℂ} {a ρ : ℝ} (hs : s.re = 0) (he : ‖ε‖ = 1)
    (ha : 0 < a) (hb : a ≤ 1) (h1 : 1-a ≤ ρ) (h2 : 2*a-1 ≤ ρ) (n : ℕ) :
    ‖parity s ε a n - (a:ℂ)^(-s)*moment s n‖ ≤ 2*ρ^n := by
  have hn : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hg : ‖avg s a 1 n - (a:ℂ)^(-s)*moment s n‖ ≤ ρ^n := by
    have hmul := norm_mul ((a:ℂ)^s) (avg s a 1 n - (a:ℂ)^(-s)*moment s n)
    rw [phase_norm hs ha, one_mul, mul_sub, ← mul_assoc, ← cpow_add _ _ hn,
      add_neg_cancel, cpow_zero, one_mul] at hmul
    rw [← hmul]
    refine (truncation hs ha hb _).trans ?_
    exact (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-a) (by linarith) (Nat.le_succ n)).trans
      (pow_le_pow_left₀ (by linarith) h1 _)
  rw [parity, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, he, one_mul, two_mul]
  exact add_le_add hg (alternating hs ha hb h1 h2 n)

theorem param_pos (L b x : ℝ) : 0 < param L b x := Real.exp_pos _

theorem phase_cont (L b : ℝ) (s : ℂ) :
    Continuous (fun x => (param L b x:ℂ)^s) := by
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (param_pos L b _).ne'),
    ← ofReal_log (param_pos L b _).le]
  unfold param
  simp_rw [Real.log_exp]
  fun_prop

theorem parity_cont (L b : ℝ) (s ε : ℂ) (n : ℕ) :
    Continuous (fun x => parity s ε (param L b x) n) := by
  unfold parity avg weight param
  fun_prop

def test (L b : ℝ) (ε : ℂ) (n : ℕ) (r k : ℤ) :=
  ∫ x in (0:ℝ)..1, (param L b x:ℂ)^freq L r * parity (freq L k) ε (param L b x) n

theorem project {L b ρ : ℝ} (hL : L ≠ 0)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, param L b x ≤ 1 ∧ 1-param L b x ≤ ρ ∧ 2*param L b x-1 ≤ ρ)
    {ε : ℂ} (he : ‖ε‖ = 1) (n : ℕ) (r k : ℤ) :
    ‖test L b ε n r k - (if k = r then moment (freq L k) n else 0)‖ ≤ 2*ρ^n := by
  have h1 := phase_cont L b (freq L r)
  have h2 := phase_cont L b (-freq L k)
  have h3 := parity_cont L b (freq L k) ε n
  have u : Continuous (fun x => (param L b x:ℂ)^freq L r * parity (freq L k) ε (param L b x) n) := h1.mul h3
  have v : Continuous (fun x => (param L b x:ℂ)^freq L r * ((param L b x:ℂ)^(-freq L k) * moment (freq L k) n)) :=
    h1.mul (h2.mul continuous_const)
  rw [test, ← orthogonal hL b r k, ← intervalIntegral.integral_sub
    (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)]
  have h : 2*ρ^n = 2*ρ^n * |(1:ℝ)-0| := by simp
  rw [h]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  obtain ⟨ha,hb,hc⟩ := hp x ⟨hx.1.le,hx.2⟩
  rw [← mul_sub, norm_mul, phase_norm (freq_re L r) (param_pos L b x), one_mul]
  exact parity_bound (freq_re L k) he (param_pos L b x) ha hb hc n

end QV.Moment
