import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Angle

open Real

/-- Maximal real correlation between an isotropic variable and a
unit-mass variable whose complex square has mean of modulus r. -/
def corr (r : ℝ) := (√(1+r) + √(1-r))/2

theorem corr_pos (r : ℝ) : 0 ≤ corr r := by
  unfold corr
  positivity

theorem corr_sq (r : ℝ) (hr : 0 ≤ r) (h : r ≤ 1) :
    (corr r)^2 = (1+√(1-r^2))/2 := by
  have hp : 0 ≤ 1+r := by linarith
  have hq : 0 ≤ 1-r := by linarith
  have e := sqrt_mul hp (1-r)
  rw [show (1+r)*(1-r)=1-r^2 by ring] at e
  unfold corr
  rw [e]
  nlinarith only [sq_sqrt hp,sq_sqrt hq]

theorem corr_le_one (r : ℝ) (hr : 0 ≤ r) (h : r ≤ 1) : corr r ≤ 1 := by
  have ht := sqrt_le_sqrt (show 1-r^2 ≤ 1 by nlinarith)
  rw [sqrt_one] at ht
  nlinarith only [corr_sq r hr h,ht]

theorem corr_one : corr 1 < 17/24 := by
  have hp := corr_sq 1 (by norm_num) le_rfl
  norm_num at hp
  nlinarith

theorem two_directions (r s a b : ℝ) (h : 4*s=a+b)
    (ha : a ≤ 2*√(1+r)) (hb : b ≤ 2*√(1-r)) : s ≤ corr r := by
  unfold corr
  linarith

theorem curve_test (x q : ℝ) (hq : q ≤ 1) (hx : 1/2 ≤ x^2)
    (h : x^2 ≤ (1+√(1-q))/2) : q ≤ 4*x^2*(1-x^2) := by
  have h' := pow_le_pow_left₀ (show 0 ≤ 2*x^2-1 by linarith)
    (show 2*x^2-1 ≤ √(1-q) by linarith) 2
  rw [sq_sqrt (by linarith : 0 ≤ 1-q)] at h'
  nlinarith only [h']

end QV.Angle
