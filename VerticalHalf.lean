import VerticalRatio

/-! A common, exactly reflected majorant and minorant for the vertical factor. -/
noncomputable section
open Complex
namespace QV.Vertical

lemma half_conj (t : ℝ) : 1 - coord (1/2) t = (starRingEnd ℂ) (coord (1/2) t) := by
  apply Complex.ext <;> simp
  ring

lemma sin_half (t : ℝ) :
    Complex.sin (Real.pi * coord (1/2) t) = ((Real.cosh (Real.pi*t) : ℝ) : ℂ) := by
  have he : Real.pi * coord (1/2) t = (Real.pi : ℂ) / 2 + ↑(Real.pi * t) * I := by
    unfold coord
    push_cast
    ring
  rw [he, sin_add_mul_I, sin_pi_div_two, cos_pi_div_two, ofReal_cosh]
  ring

theorem gamma_half (t : ℝ) :
    ‖Gamma (coord (1/2) t)‖^2 = Real.pi / Real.cosh (Real.pi*t) := by
  have h := Gamma_mul_Gamma_one_sub (coord (1/2) t)
  rw [half_conj, Gamma_conj, mul_conj, sin_half] at h
  rw [Complex.sq_norm, ← Complex.ofReal_inj, Complex.ofReal_div]
  exact h

lemma cosh_window (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  constructor
  · exact div_le_div_of_nonneg_right (Real.exp_abs_le x) (by norm_num)
  · linarith [Real.exp_le_exp.mpr (le_abs_self x),
              Real.exp_le_exp.mpr (neg_le_abs x)]

def loss (t : ℝ) := Real.exp (- (Real.pi * |t|) / 2)

lemma loss_pos (t : ℝ) : 0 < loss t := Real.exp_pos _

lemma loss_sq (t : ℝ) : loss t ^ 2 = 1 / Real.exp |Real.pi * t| := by
  unfold loss
  rw [sq, ← Real.exp_add, abs_mul, abs_of_pos Real.pi_pos, one_div, ← Real.exp_neg]
  congr 1
  ring

theorem gamma_half_window (t : ℝ) :
    Real.sqrt Real.pi * loss t ≤ ‖Gamma (coord (1/2) t)‖ ∧
    ‖Gamma (coord (1/2) t)‖ ≤ Real.sqrt (2*Real.pi) * loss t := by
  obtain ⟨hl,hu⟩ := cosh_window (Real.pi*t)
  have hpos := Real.cosh_pos (Real.pi*t)
  have ht := loss_pos t
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, loss_sq, gamma_half, mul_one_div]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hpos hu
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), loss_sq, gamma_half, mul_one_div]
    rw [div_le_div_iff₀ hpos (Real.exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]

lemma norm_window {x : ℝ} (hx : 1/2 ≤ x) (t : ℝ) :
    (1 + |t|) / 4 ≤ ‖coord x t‖ ∧ ‖coord x t‖ ≤ x + |t| := by
  have hr := Complex.re_le_norm (coord x t)
  have hi := Complex.abs_im_le_norm (coord x t)
  rw [coord_re] at hr
  rw [coord_im] at hi
  refine ⟨by linarith, ?_⟩
  have hx' : 0 ≤ x := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_coord]
  nlinarith [mul_nonneg hx' (abs_nonneg t), sq_abs t]

lemma coord_add (x t r : ℝ) : coord (x+r) t = coord x t + r := by
  unfold coord
  push_cast
  ring

lemma gamma_shift {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖Gamma (coord (x+1) t)‖ = ‖coord x t‖ * ‖Gamma (coord x t)‖ := by
  rw [coord_add, ofReal_one, Gamma_add_one _ (coord_ne hx t), norm_mul]

end QV.Vertical
