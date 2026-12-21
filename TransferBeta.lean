import MomentProject
import Mathlib.Analysis.Normed.Group.Tannery

/-! Pointwise Euler limit and domination for the high residues in one row.
Here s = -i y. -/
noncomputable section
open Complex Finset Filter Topology QV.Moment
namespace QV.Transfer

def beta (s : ℂ) (n : ℕ) : ℂ :=
    n.factorial / ∏ j ∈ range n, (s+1+j)

theorem beta_eq (s : ℂ) (n : ℕ) :
    beta s n = ∏ j ∈ range n, ((j+1:ℂ)/(s+1+j)) := by
  rw [beta, prod_div_distrib, Nat.factorial_eq_prod_range_add_one]
  push_cast
  rfl

theorem beta_step (s : ℂ) (n : ℕ) :
    beta s (n+1) = beta s n * ((n+1:ℂ)/(s+1+n)) := by
  rw [beta_eq, prod_range_succ, beta_eq]

theorem bound_term {s : ℂ} (hs : s.re = 0) (n : ℕ) :
    ‖(n+1:ℂ)/(s+1+n)‖ ≤ 1 := by
  have hl : (n:ℝ)+1 ≤ ‖s+1+n‖ := by
    have hh := (le_abs_self _).trans (abs_re_le_norm (s+1+n))
    simp only [add_re, hs, zero_add, one_re, natCast_re] at hh
    linarith
  have h0 : 0 < ‖s+1+n‖ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [norm_div, div_le_one h0]
  exact ((norm_add_le _ _).trans (by simpa only [norm_one,norm_natCast] using hl))

theorem beta_le {s : ℂ} (hs : s.re = 0) {d n : ℕ} (hn : d ≤ n) :
    ‖beta s n‖ ≤ ‖beta s d‖ := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [beta_step, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bound_term hs n)).trans ih

theorem scaled_beta (s : ℂ) (h : s ≠ 0) (n : ℕ) :
    (n:ℂ)^s * beta s n = s * GammaSeq s n := by
  unfold beta GammaSeq
  rw [prod_range_succ', Nat.cast_zero, add_zero]
  have he : (∏ j ∈ range n, (s+((j+1:ℕ):ℂ))) = ∏ j ∈ range n, (s+1+j) := by
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [he, ← div_div, mul_div_cancel₀ _ h, mul_div_assoc]

theorem beta_limit {s : ℂ} (hs : s.re = 0) :
    Tendsto (fun n : ℕ => (n:ℂ)^s * beta s n) atTop (𝓝 (Gamma (s+1))) := by
  by_cases h : s=0
  · subst s
    have hb (n : ℕ) : beta 0 n = 1 := by
      rw [beta_eq]
      apply prod_eq_one
      intro j _
      rw [zero_add, add_comm (1:ℂ), div_self]
      exact_mod_cast (show j+1 ≠ 0 by omega)
    simp [hb, Gamma_one]
  · simp_rw [scaled_beta _ h]
    rw [Gamma_add_one s h]
    exact (GammaSeq_tendsto_Gamma _).const_mul _

theorem spin_norm (k : ℤ) (x : ℝ) : ‖spin k x‖ = 1 := by
  simp [spin,norm_exp]

theorem log_split {L : ℝ} (hL : L ≠ 0) (k : ℤ) {m : ℕ} (hm : m ≠ 0)
    (n : ℕ) : (m:ℂ)^(-freq L k) =
       spin k (Real.log m / L - n) := by
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← ofReal_natCast, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hm'.ne'),
    ← ofReal_log hm'.le, freq, spin]
  have h : (L:ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  have he : (Real.log m:ℂ) * -(-(k:ℂ)*(2*Real.pi*I)/L) =
      (k:ℂ)*(2*Real.pi*I)*((Real.log m / L - n:ℝ):ℂ) +
      ((k*n:ℤ):ℂ)*(2*Real.pi*I) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem rounded_limit {L : ℝ} (hL : L ≠ 0) (k : ℤ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {x : ℝ}
    (hx : Tendsto (fun n => Real.log (m n)/L-n) atTop (𝓝 x)) :
    Tendsto (fun n => beta (freq L k) (m n)) atTop
         (𝓝 (spin k x * Gamma (freq L k+1))) := by
  have hs : Continuous (spin k) := by unfold spin; fun_prop
  have ht := ((hs.tendsto _).comp hx).mul ((beta_limit (freq_re L k)).comp hm)
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  rw [← log_split hL k hn.ne' n, ← mul_assoc,
    ← cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne'), neg_add_cancel, cpow_zero, one_mul]

end QV.Transfer
