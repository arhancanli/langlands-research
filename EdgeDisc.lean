import PeriodDisc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! A boundary circle only distance exp(-N⁻²) in relative radius
from the inner one transfers errors even with a quadratic outer cost. -/
noncomputable section
open Complex Metric Set
namespace QV.Edge

def near (R N : ℝ) := R * Real.exp (-(1/N^2))
def far (R N : ℝ) := near R N * Real.exp 1

variable {R N c A : ℝ}

theorem disk_order (hr : 0 < R) (hn : 1 < N) :
    0 < near R N ∧ near R N < R ∧ R < far R N := by
  have hn2 : 1 < N^2 := by nlinarith
  have h : 0 < 1/N^2 := by positivity
  have h' : 1/N^2 < 1 := (div_lt_one (by positivity)).mpr hn2
  refine ⟨mul_pos hr (Real.exp_pos _), ?_, ?_⟩
  · exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold far near
  rw [mul_assoc, ← Real.exp_add]
  exact lt_mul_of_one_lt_right hr (Real.one_lt_exp_iff.mpr (by linarith))

theorem log_ratio (hr : 0 < R) (N : ℝ) :
    (Real.log R - Real.log (near R N)) /
    (Real.log (far R N) - Real.log (near R N)) = 1/N^2 := by
  have h : 0 < near R N := mul_pos hr (Real.exp_pos _)
  unfold far
  rw [Real.log_mul h.ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold near
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem boundary (hr : 0 < R) (hn : 1 < N) {f : ℂ → ℂ} {z x : ℂ}
    (hx : ‖x-z‖=R)
    (hd : DifferentiableOn ℂ f (closedBall z (far R N)))
    (hi : ∀ y ∈ closedBall z (near R N), ‖f y‖ ≤ Real.exp (-c*N))
    (ho : ∀ y ∈ closedBall z (far R N), ‖f y‖ ≤ Real.exp (A*N^2)) :
    ‖f x‖ ≤ Real.exp (-c*N + c/N + A) := by
  obtain ⟨hp,hq,hs⟩ := disk_order hr hn
  have h := QV.Period.three_bound f z hp (hq.trans hs) hd hi ho x
    (hx.symm ▸ hq : near R N < ‖x-z‖) (le_trans hx.le hs.le)
  dsimp only at h
  rw [hx, log_ratio hr, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h
  have h0 : N ≠ 0 := by linarith
  convert h using 2
  field_simp
  ring

end QV.Edge
