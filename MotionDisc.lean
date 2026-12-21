import EdgeDisc
import DiscBalance

/-! Interpolate past the tangent radius and count zeros on smaller discs. -/
noncomputable section
open Complex Metric Set
namespace QV.Edge

variable {R N c A η : ℝ} {f : ℂ → ℂ} {z x : ℂ}

def reach (R N η : ℝ) := R * Real.exp (η/N)
def cost (N c A η : ℝ) := -(c - η*A)*N + c/N + c*η + A

theorem gap_eq (hr : 0 < R) (N η : ℝ) :
    Real.log (reach R N η) - Real.log (near R N) = η/N + 1/N^2 := by
  unfold reach near
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem gap_budget (hn : 0 < N) (hc : 0 ≤ c) (ha : 0 ≤ A) {t : ℝ}
    (ht : t ≤ η/N + 1/N^2) :
    -c*N * (1-t) + A*N^2*t ≤ cost N c A η := by
  have hu : 0 ≤ c*N + A*N^2 := by positivity
  calc
    _ ≤ -c*N * (1-(η/N+1/N^2)) + A*N^2*(η/N+1/N^2) := by
      nlinarith only [mul_le_mul_of_nonneg_left ht hu]
    _ = _ := by unfold cost; field_simp; ring

theorem reach_bound (hr : 0 < R) (hn : 1 < N) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (he : 0 ≤ η) (hsmall : η/N+1/N^2 ≤ 1)
    (hd : DifferentiableOn ℂ f (closedBall z (far R N)))
    (hi : ∀ y ∈ closedBall z (near R N), ‖f y‖ ≤ Real.exp (-c*N))
    (ho : ∀ y ∈ closedBall z (far R N), ‖f y‖ ≤ Real.exp (A*N^2))
    (hx : x ∈ closedBall z (reach R N η)) :
    ‖f x‖ ≤ Real.exp (cost N c A η) := by
  obtain ⟨hp,hq,hs⟩ := disk_order hr hn
  have h0 : 0 < N := by linarith
  have hfb : Real.log (far R N) - Real.log (near R N) = 1 := by
    unfold far
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [mem_closedBall,dist_eq_norm] at hx
  rcases le_or_gt ‖x-z‖ (near R N) with h|h
  · have hh := gap_budget (η := η) (t := 0) h0 hc ha (by positivity)
    simp only [sub_zero, mul_one, mul_zero, add_zero] at hh
    exact (hi x (by rwa [mem_closedBall,dist_eq_norm])).trans (Real.exp_le_exp.mpr hh)
  have hj : Real.log ‖x-z‖ - Real.log (near R N) ≤ η/N + 1/N^2 := by
    rw [← gap_eq hr]
    exact sub_le_sub (Real.log_le_log (hp.trans h) hx) le_rfl
  have hf : ‖x-z‖ ≤ far R N :=
    (Real.log_le_log_iff (hp.trans h) (hr.trans hs)).mp (by linarith)
  have hu := QV.Period.three_bound f z hp (hq.trans hs) hd hi ho x h hf
  dsimp only at hu
  rw [hfb,div_one, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hu
  exact hu.trans (Real.exp_le_exp.mpr (gap_budget h0 hc ha hj))

theorem tangent_room (hr : 0 < R) (hn : 0 < N)
    {a : ℂ} {s : ℝ} (hz : ‖x-z‖ = R)
    (hax : ‖a-x‖ ≤ η*R/(2*N)) (hs : s ≤ η*R/(2*N)) :
    closedBall a s ⊆ closedBall z (reach R N η) := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub w a z
  have h2 := norm_sub_le_norm_sub_add_norm_sub a x z
  have h3 : η*R/(2*N) + η*R/(2*N) = R*(η/N) := by field_simp; ring
  unfold reach
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (η/N)) hr.le]

end QV.Edge
