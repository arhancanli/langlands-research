import DiscRouche

/-! If f approximates a holomorphic multiple of p on the boundary, the
signed count for the meromorphic quotient f/p is nonnegative. -/
noncomputable section
open Metric Set MeromorphicOn
namespace QV.Disc

variable {f g p : ℂ → ℂ} {c z : ℂ} {R : ℝ}

theorem nonneg (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    0 ≤ number f c R := by
  exact finsum_nonneg (fun x => hf.divisor_nonneg x)

theorem add_counts (hf : MeromorphicOn f (closedBall c R))
    (hg : MeromorphicOn g (closedBall c R)) (hz : z ∈ closedBall c R)
    (hfz : meromorphicOrderAt f z = 0) (hgz : meromorphicOrderAt g z = 0) :
    number (f*g) c R = number f c R + number g c R := by
  have hu {a : ℂ → ℂ} (h : MeromorphicOn a (closedBall c R))
      (h0 : meromorphicOrderAt a z = 0) : ∀ x ∈ closedBall c R, meromorphicOrderAt a x ≠ ⊤ :=
    fun _ hx => h.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall hz hx
      (by simp [h0])
  unfold number
  rw [hf.divisor_mul hg (hu hf hfz) (hu hg hgz)]
  exact finsum_add_distrib
    ((divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R))
    ((divisor g (closedBall c R)).finiteSupport (isCompact_closedBall c R))

theorem inv_count (g : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    number g⁻¹ c R = -number g c R := by
  unfold number
  rw [divisor_inv]
  rw [← finsum_neg_distrib]; rfl

theorem quotient_count (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hp : AnalyticOnNhd ℂ p (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖p z * g z - f z‖ < ‖f z‖) :
    number (f/p) c R = number g c R := by
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x:=c)).mpr hr.le
  have hu := sphere_subset_closedBall hz
  have h0 : f z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hs z hz))
  have hm : p z * g z ≠ 0 := by
    intro hh
    have he := hs z hz
    rw [hh, zero_sub, norm_neg] at he
    exact he.false
  have hv {a : ℂ → ℂ} (h : AnalyticOnNhd ℂ a (closedBall c R)) (hn : a z ≠ 0) :
      meromorphicOrderAt a z = 0 := by
    rw [(h z hu).meromorphicOrderAt_eq, (h z hu).analyticOrderAt_eq_zero.mpr hn]
    simp
  have hfz := hv hf h0
  have hpz := hv hp (left_ne_zero_of_mul hm)
  have hgz := hv hg (right_ne_zero_of_mul hm)
  have hi : meromorphicOrderAt p⁻¹ z = 0 := by rw [meromorphicOrderAt_inv, hpz, neg_zero]
  have hmg : AnalyticOnNhd ℂ (p*g) (closedBall c R) := hp.mul hg
  rw [div_eq_mul_inv, add_counts hf.meromorphicOn hp.meromorphicOn.inv hu hfz hi,
    inv_count, rouche hr hf hmg hs, add_counts hp.meromorphicOn hg.meromorphicOn hu hpz hgz]
  abel

theorem balance (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hp : AnalyticOnNhd ℂ p (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖p z * g z - f z‖ < ‖f z‖) :
    0 ≤ number (f/p) c R :=
  (quotient_count hr hf hp hg hs).symm ▸ nonneg hg

end QV.Disc
