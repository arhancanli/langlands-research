import MotionDisc

/-! A single estimate from the two error bounds to the signed divisor count.
Only the numerator needs a boundary lower bound. -/
noncomputable section
open Complex Metric Set
namespace QV.Edge

variable {R N c A η : ℝ} {f p g : ℂ → ℂ} {z x a : ℂ} {s : ℝ}

theorem reach_le (hr : 0 < R) (hsmall : η/N+1/N^2 ≤ 1) :
    reach R N η ≤ far R N := by
  have hp : 0 < near R N := mul_pos hr (Real.exp_pos _)
  have hl : Real.log (far R N) - Real.log (near R N) = 1 := by
    unfold far
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  apply (Real.log_le_log_iff (mul_pos hr (Real.exp_pos _)) (mul_pos hp (Real.exp_pos _))).mp
  change Real.log (reach R N η) ≤ Real.log (far R N)
  linarith [gap_eq hr N η]

theorem count_near_edge (hr : 0 < R) (hn : 1 < N) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (he : 0 ≤ η) (hsmall : η/N+1/N^2 ≤ 1)
    (hz : ‖x-z‖ = R) (hax : ‖a-x‖ ≤ η*R/(2*N)) (hs : s ≤ η*R/(2*N)) (hs' : 0 < s)
    (hf : AnalyticOnNhd ℂ f (closedBall z (far R N)))
    (hp : AnalyticOnNhd ℂ p (closedBall z (far R N)))
    (hg : AnalyticOnNhd ℂ g (closedBall z (far R N)))
    (hi : ∀ y ∈ closedBall z (near R N), ‖p y * g y - f y‖ ≤ Real.exp (-c*N))
    (ho : ∀ y ∈ closedBall z (far R N), ‖p y * g y - f y‖ ≤ Real.exp (A*N^2))
    (hl : ∀ y ∈ sphere a s, Real.exp (cost N c A η) < ‖f y‖) :
    0 ≤ QV.Disc.number (f/p) a s := by
  have h1 := tangent_room hr (zero_lt_one.trans hn) hz hax hs
  have h2 := h1.trans (closedBall_subset_closedBall (reach_le hr hsmall))
  apply QV.Disc.balance hs' (hf.mono h2) (hp.mono h2) (hg.mono h2)
  intro y hy
  have hd := ((hp.mul hg).sub hf).differentiableOn
  exact (reach_bound hr hn hc ha he hsmall hd hi ho (h1 (sphere_subset_closedBall hy))).trans_lt
    (hl y hy)

end QV.Edge
