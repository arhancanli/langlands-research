import AnnularJensen
import Mathlib.Topology.Instances.Int

/-! Rouché's theorem for complex analytic functions from Jensen's formula.
Boundary strict inequality gives a common zero-free annulus along the segment. -/
noncomputable section
open Metric Set Real
namespace QV.Disc

variable {f g : ℂ → ℂ} {c : ℂ} {r R : ℝ}

theorem collar (hr : 0 < R)
    (hf : ContinuousOn f (closedBall c R)) (hg : ContinuousOn g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖g z-f z‖ < ‖f z‖) :
    ∃ r, 0 < r ∧ r < R ∧
      ∀ z ∈ closedBall c R, r ≤ dist z c → ‖g z-f z‖ < ‖f z‖ := by
  let bad := {z ∈ closedBall c R | ‖f z‖ ≤ ‖g z-f z‖}
  have hk : IsCompact bad :=
    (isCompact_closedBall c R).of_isClosed_subset
      (isClosed_closedBall.isClosed_le hf.norm (hg.sub hf).norm) (fun _ h => h.1)
  by_cases he : bad.Nonempty
  · obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn he (continuous_id.dist (continuous_const (y:=c))).continuousOn
    have hd : dist z c < R := by
      refine (mem_closedBall.mp hz.1).lt_of_ne ?_
      intro h
      exact (hs z (mem_sphere.mpr h)).not_ge hz.2
    obtain ⟨a,ha,hb⟩ := exists_between hd
    refine ⟨a, (dist_nonneg (x:=z) (y:=c)).trans_lt ha, hb, ?_⟩
    intro x hx hh
    by_contra! h
    exact (ha.trans_le hh).not_ge (hm (show x ∈ bad from ⟨hx,h⟩))
  refine ⟨R/2, by linarith, by linarith, ?_⟩
  intro z hz _
  exact lt_of_not_ge (fun h => he ⟨z,hz,h⟩)

abbrev UnitInterval := Set.Icc (0:ℝ) 1
def blend (f g : ℂ → ℂ) (t : UnitInterval) (z : ℂ) :=
    f z + (t.val:ℂ)*(g z - f z)

theorem blend_regular (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (t : UnitInterval) :
    AnalyticOnNhd ℂ (blend f g t) (closedBall c R) :=
  hf.add (analyticOnNhd_const.mul (hg.sub hf))

theorem blend_ne {z : ℂ} (h : ‖g z - f z‖ < ‖f z‖) (t : UnitInterval) :
    blend f g t z ≠ 0 := by
  intro he
  have he' : (t.val:ℂ)*(g z-f z) = -f z := eq_neg_of_add_eq_zero_right he
  have hn := congrArg norm he'
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1] at hn
  have hd := mul_le_of_le_one_left (norm_nonneg (g z - f z)) t.property.2
  linarith

theorem mean_cont (hr : 0 ≤ r) (hrr : r ≤ R)
    (hf : ContinuousOn f (closedBall c R)) (hg : ContinuousOn g (closedBall c R))
    (hs : ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖) :
    Continuous (fun t : UnitInterval => boundaryMean (blend f g t) c r) := by
  let z : UnitInterval × ℝ → ℂ := fun x => circleMap c r x.2
  have hc : Continuous z := by unfold z; fun_prop [circleMap]
  have hz (x : UnitInterval × ℝ) : z x ∈ sphere c r := circleMap_mem_sphere c hr _
  have hu (x : UnitInterval × ℝ) : z x ∈ closedBall c R :=
    closedBall_subset_closedBall hrr (sphere_subset_closedBall (hz x))
  have hfc := hf.comp_continuous hc hu
  have hgc := hg.comp_continuous hc hu
  have hv : Continuous (fun x : UnitInterval × ℝ => blend f g x.1 (z x)) :=
    hfc.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hgc.sub hfc))
  have hl := hv.norm.log (fun x => norm_ne_zero_iff.mpr (blend_ne (hs _ (hz x)) x.1))
  unfold boundaryMean Real.circleAverage
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (t : UnitInterval) (a : ℝ) => Real.log ‖blend f g t (circleMap c r a)‖)
    hl 0 (2*Real.pi)).const_smul ((2*Real.pi)⁻¹)

theorem rouche (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖g z-f z‖ < ‖f z‖) :
    number f c R = number g c R := by
  obtain ⟨r,ha,hb,h⟩ := collar hr hf.continuousOn hg.continuousOn hs
  let N := fun t : UnitInterval => number (blend f g t) c R
  have ho := mean_cont hr.le le_rfl hf.continuousOn hg.continuousOn hs
  have hi := mean_cont ha.le hb.le hf.continuousOn hg.continuousOn (fun z hz =>
    h z (closedBall_subset_closedBall hb.le (sphere_subset_closedBall hz))
      (mem_sphere.mp hz).ge)
  have hu : Continuous N := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    apply Continuous.congr ((ho.sub hi).div_const (Real.log R - Real.log r))
    intro t
    change (boundaryMean (blend f g t) c R - boundaryMean (blend f g t) c r) / _ =
      (number (blend f g t) c R : ℝ)
    rw [annulus ha hb (blend_regular hf hg t) (fun z hz ht => blend_ne (h z hz ht.le) t),
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Real.log_lt_log ha hb).ne')]
  have hc := (isPreconnected_range hu).subsingleton
  let a : UnitInterval := ⟨0,le_rfl,zero_le_one⟩
  let b : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
  have eq := hc (Set.mem_range_self (f:=N) a) (Set.mem_range_self (f:=N) b)
  have e0 : blend f g a = f := by funext z; simp [a,blend]
  have e1 : blend f g b = g := by funext z; simp [b,blend]
  unfold N at eq
  rwa [e0,e1] at eq

end QV.Disc
