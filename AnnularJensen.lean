import Mathlib.Analysis.Complex.JensenFormula

/-! Count zeros with multiplicity from two concentric averages.
The center itself is allowed to be a zero. -/
noncomputable section
open Metric Set MeromorphicOn Real
namespace QV.Disc

def number (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℤ :=
  ∑ᶠ z, divisor f (closedBall c R) z

def boundaryMean (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℝ :=
  circleAverage (fun z => Real.log ‖f z‖) c R

variable {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}

theorem jensen (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    boundaryMean f c R =
      ∑ᶠ z, (divisor f (closedBall c R) z : ℝ) * (Real.log R - Real.log ‖c-z‖)
      + Real.log ‖meromorphicTrailingCoeffAt f c‖ := by
  have hc := (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hf' : MeromorphicOn f (closedBall c |R|) := by
    rw [abs_of_pos hr]; exact hf.meromorphicOn
  have he := hf'.circleAverage_log_norm hr.ne'
  rw [abs_of_pos hr] at he
  unfold boundaryMean
  rw [he, countingFunction_finsum_eq_finsum_add (c := c) hr.ne' hc]

theorem same_divisor (hrr : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ closedBall c R, r < dist z c → f z ≠ 0) :
    ⇑(divisor f (closedBall c r)) = ⇑(divisor f (closedBall c R)) := by
  funext z
  by_cases hs : z ∈ closedBall c r
  · have hsub := closedBall_subset_closedBall (x := c) hrr
    rw [(hf.mono hsub).meromorphicOn.divisor_apply hs, hf.meromorphicOn.divisor_apply (hsub hs)]
  rw [divisor_def, ite_eq_right (fun h => hs h.2)]
  by_cases hb : z ∈ closedBall c R
  · have hz := hn z hb (lt_of_not_ge (fun h => hs (mem_closedBall.mpr h)))
    rw [hf.divisor_apply hb, (hf z hb).analyticOrderAt_eq_zero.mpr hz]
    simp
  rw [divisor_def, ite_eq_right (fun h => hb h.2)]

theorem annulus (hr : 0 < r) (hrr : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ closedBall c R, r < dist z c → f z ≠ 0) :
    boundaryMean f c R - boundaryMean f c r =
    (number f c R : ℝ) * (Real.log R - Real.log r) := by
  have hc := (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hs (a : ℝ) : Function.HasFiniteSupport (fun z =>
      (divisor f (closedBall c R) z : ℝ) * (Real.log a - Real.log ‖c-z‖)) :=
    hc.subset (fun z _ => by simp_all)
  rw [jensen (hr.trans hrr) hf, jensen hr (hf.mono (closedBall_subset_closedBall hrr.le)),
    add_sub_add_right_eq_sub, same_divisor hrr.le hf hn, ← finsum_sub_distrib (hs R) (hs r)]
  have hcast : (number f c R : ℝ) = ∑ᶠ z, (divisor f (closedBall c R) z : ℝ) :=
    map_finsum (Int.castRingHom ℝ) hc
  rw [hcast, finsum_mul]
  apply finsum_congr
  intro z
  ring

end QV.Disc
