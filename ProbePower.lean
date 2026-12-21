import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The real coefficients of Q and Q² in the one-height argument.
The product is accessed via its defining functional equation. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace QV.Probe

def coeff (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -q^n/(1-q^(n+1))*coeff q n

def power (q x : ℝ) := ∑' n : ℕ, coeff q n * x^n

def square (q : ℝ) (n : ℕ) :=
  ∑ ij ∈ antidiagonal n, coeff q ij.1 * coeff q ij.2

variable {q : ℝ}

theorem summable_coeff (hq : 0 < q) (h1 : q < 1) (x : ℝ) :
    Summable (fun n : ℕ => coeff q n * x^n) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1
  have hz : Tendsto (fun n : ℕ => ‖-q^n / (1-q^(n+1)) * x‖) atTop (𝓝 0) := by
    simp only [pow_succ]
    simpa using ((((ht.neg).div (tendsto_const_nhds.sub (ht.mul_const q))
      (by simp : (1:ℝ)-0*q ≠ 0)).mul_const x).norm)
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn
  rw [coeff, pow_succ x, show -q^n/(1-q^(n+1))*coeff q n*(x^n*x) =
    (-q^n/(1-q^(n+1))*x)*(coeff q n*x^n) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

theorem recurrence (hq : 0 < q) (h1 : q < 1) (x : ℝ) (n : ℕ) :
    coeff q (n+1) * x^(n+1) = coeff q (n+1) * (q*x)^(n+1) -
           x * (coeff q n * (q*x)^n) := by
  have hn : 1-q^(n+1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq.le h1 (by omega : n+1 ≠ 0)).ne'
  rw [coeff, mul_pow, mul_pow]
  field_simp
  ring

theorem functional (hq : 0 < q) (h1 : q < 1) (x : ℝ) :
    power q x = (1-x)*power q (q*x) := by
  have a := summable_coeff hq h1 x
  have b := summable_coeff hq h1 (q*x)
  have c := (summable_nat_add_iff 1).mpr b
  unfold power
  rw [a.tsum_eq_zero_add]
  simp_rw [recurrence hq h1 x]
  rw [Summable.tsum_sub c (b.mul_left x), tsum_mul_left]
  have hh := b.tsum_eq_zero_add
  simp only [coeff, pow_zero, one_mul] at hh ⊢
  linarith

theorem all_zeros (hq : 0 < q) (h1 : q < 1) (h : ℕ) :
    power q (q⁻¹^h) = 0 := by
  induction h with
  | zero => rw [pow_zero, functional hq h1, sub_self, zero_mul]
  | succ h ih =>
    rw [functional hq h1, pow_succ, show q*(q⁻¹^h*q⁻¹)=q⁻¹^h by field_simp, ih, mul_zero]

theorem square_summable (hq : 0 < q) (h1 : q < 1) (x : ℝ) :
    Summable fun n : ℕ => ‖square q n * x^n‖ := by
  have h := (summable_coeff hq h1 x).norm
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm h h
  refine hs.congr fun n => ?_
  rw [square, sum_mul]
  congr 1
  refine sum_congr rfl fun ij hij => ?_
  have hh := mem_antidiagonal.mp hij
  rw [← hh, pow_add]
  ring

theorem square_zero (hq : 0 < q) (h1 : q < 1) : ∑' n, square q n = 0 := by
  have hs : Summable (coeff q) := by simpa using summable_coeff hq h1 1
  have e : ∑' n, coeff q n = 0 := by simpa [power] using all_zeros hq h1 0
  rw [show (∑' n, square q n) = _ from
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.norm hs.norm).symm, e, zero_mul]

theorem linear_bound (n : ℕ) : (n:ℝ) ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]

theorem weighted_coeff (hq : 0 < q) (h1 : q < 1) :
    Summable fun n : ℕ => (n:ℝ)*coeff q n := by
  refine Summable.of_norm_bounded (summable_coeff hq h1 2).norm fun n => ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
     Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^n), mul_comm]
  exact mul_le_mul_of_nonneg_left (linear_bound n) (norm_nonneg _)

theorem square_linear (hq : 0 < q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n:ℝ)*square q n) 0 := by
  have hc : Summable (coeff q) := by simpa using summable_coeff hq h1 1
  have e : ∑' n, coeff q n = 0 := by simpa [power] using all_zeros hq h1 0
  have hw := weighted_coeff hq h1
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hw.norm hc.norm).of_norm.hasSum
  have g := (summable_norm_sum_mul_antidiagonal_of_summable_norm hc.norm hw.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hw.norm hc.norm, e, mul_zero] at h
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc.norm hw.norm, e, zero_mul] at g
  have both := h.add g
  rw [add_zero] at both
  refine both.congr_fun fun n => ?_
  simp only [square, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (n:ℝ) = ij.1 + (ij.2 : ℝ) := by exact_mod_cast (mem_antidiagonal.mp hij).symm
  rw [he]
  ring

theorem affine_cancel (hq : 0 < q) (h1 : q < 1) (a b : ℝ) :
    HasSum (fun n => (a + b*n) * square q n) 0 := by
  have hs : Summable (square q) := by simpa using (square_summable hq h1 1).of_norm
  have hz := hs.hasSum
  rw [square_zero hq h1] at hz
  have t := (hz.mul_left a).add ((square_linear hq h1).mul_left b)
  simp only [mul_zero,add_zero] at t
  refine t.congr_fun fun n => ?_
  ring

end QV.Probe
