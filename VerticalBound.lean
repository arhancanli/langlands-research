import VerticalHalf

/-! Bounds uniform in the integer shift and in the imaginary coordinate.
No unspecified dependence on a Gamma argument growing along the line. -/
noncomputable section
open Complex
namespace QV.Vertical

def low (x : ℝ) := Real.sqrt Real.pi / Real.Gamma (1/2) * Real.Gamma x
def high (x : ℝ) := Real.sqrt (2*Real.pi) / Real.Gamma (1/2 + 1) * Real.Gamma x

theorem base_window {x : ℝ} (ha : 1/2 ≤ x) (hb : x ≤ 1/2+1) (t : ℝ) :
    low x * loss t ≤ ‖Gamma (coord x t)‖ ∧
    ‖Gamma (coord x t)‖ ≤ high x * loss t * (1+|t|) := by
  have hp : 0 < x := by linarith
  have ht := loss_pos t
  have hg := Real.Gamma_pos_of_pos hp
  have h0 : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 : 0 < Real.Gamma (1/2+1) := Real.Gamma_pos_of_pos (by norm_num)
  obtain ⟨hl,hu⟩ := gamma_half_window t
  constructor
  · have h := ratio_monotone (by norm_num) ha t
    unfold ratio at h
    rw [div_le_div_iff₀ h0 hg] at h
    unfold low
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h0]
    linarith only [h,mul_le_mul_of_nonneg_right hl hg.le]
  · have h := ratio_monotone hp hb t
    unfold ratio at h
    rw [div_le_div_iff₀ hg h1, gamma_shift (by norm_num)] at h
    have h' : ‖coord (1/2) t‖ ≤ 1+|t| :=
      (norm_window (x:=1/2) le_rfl t).2.trans (by linarith)
    have h'' := mul_le_mul_of_nonneg_right
      (mul_le_mul h' hu (norm_nonneg _) (by positivity)) hg.le
    unfold high
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith only [h, h'']

def base (t : ℝ) := (1 + |t|) / 4
def top (x t : ℝ) (m : ℕ) := x + m + |t|

theorem gamma_lower {x : ℝ} (ha : 1/2 ≤ x) (t : ℝ) (m : ℕ) :
    ‖Gamma (coord x t)‖ * (base t)^m ≤ ‖Gamma (coord (x+m) t)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 1/2 ≤ x + (m:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hp : 0 < x + (m:ℝ) := by linarith
    rw [Nat.cast_succ, ← add_assoc, gamma_shift hp, pow_succ', mul_left_comm]
    exact mul_le_mul (norm_window hm t).1 ih (by unfold base; positivity) (by positivity)

theorem gamma_upper {x : ℝ} (ha : 1/2 ≤ x) (t : ℝ) (m : ℕ) :
    ‖Gamma (coord (x+m) t)‖ ≤ ‖Gamma (coord x t)‖ * (top x t m)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 1/2 ≤ x + (m:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hp : 0 < x + (m:ℝ) := by linarith
    have ht : 0 ≤ top x t m := by unfold top; positivity
    have hl : top x t m ≤ top x t (m+1) := by unfold top; push_cast; linarith
    have hi := ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hl m) (norm_nonneg _))
    rw [Nat.cast_succ, ← add_assoc, gamma_shift hp, pow_succ']
    rw [mul_left_comm ‖Gamma (coord x t)‖]
    exact mul_le_mul ((norm_window hm t).2.trans hl) hi (norm_nonneg _) (ht.trans hl)

theorem vertical_gamma {x : ℝ} (ha : 1/2 ≤ x) (hb : x ≤ 1/2+1) (t : ℝ) (m : ℕ) :
    low x * loss t * (base t)^m ≤ ‖Gamma (coord (x+m) t)‖ ∧
    ‖Gamma (coord (x+m) t)‖ ≤ high x * loss t * (1+|t|) * (top x t m)^m := by
  obtain ⟨hl,hu⟩ := base_window ha hb t
  have hx : 0 < x := by linarith
  refine ⟨le_trans ?_ (gamma_lower ha t m), (gamma_upper ha t m).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hl (by unfold base; positivity)
  · exact mul_le_mul_of_nonneg_right hu (by unfold top; positivity)

end QV.Vertical
