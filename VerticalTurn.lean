import VerticalBound

/-! Exact compensation of vertical oscillation and the fourth power of
the Gamma factor along a shifted logarithmic height. -/
noncomputable section
open Complex
namespace QV.Vertical

def turn (t : ℝ) : ℝ :=
  if t < 0 then -(Real.pi - 1/(1+|t|)) else Real.pi - 1/(1+|t|)

def centre (t : ℝ) := 2 * Real.log (base t)

lemma base_pos (t : ℝ) : 0 < base t := by unfold base; positivity

lemma turn_window (t : ℝ) :
    |turn t| = Real.pi - 1 / (1+|t|) ∧ |turn t| < Real.pi := by
  have h : 1/(1+|t|) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_nonneg t]
  have hp : 0 < Real.pi - 1/(1+|t|) := by linarith [Real.two_le_pi]
  have hh : |turn t| = Real.pi - 1/(1+|t|) := by
    unfold turn
    split
    · rw [abs_neg, abs_of_pos hp]
    · exact abs_of_pos hp
  exact ⟨hh,hh.trans_lt (sub_lt_self _ (by positivity))⟩

lemma turn_eq (t : ℝ) :
    t * turn t = Real.pi * |t| - |t|/(1+|t|) := by
  unfold turn
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]
    ring

lemma phase_exact (t : ℝ) :
    Real.exp (-(2*t)*turn t) = loss t ^ 4 * Real.exp (2*|t|/(1+|t|)) := by
  unfold loss
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [neg_mul,mul_assoc,turn_eq]
  push_cast
  ring

lemma centre_exact (t : ℝ) (m : ℕ) :
    Real.exp (2*m*centre t) = (base t ^ m)^4 := by
  unfold centre
  have h := Real.exp_log (base_pos t)
  conv_rhs => rw [← h, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma low_pos {x : ℝ} (ha : 1/2 ≤ x) : 0 < low x := by
  have hp : 0 < x := by linarith
  have hg := Real.Gamma_pos_of_pos hp
  have h0 : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
  unfold low
  positivity

theorem balanced {x : ℝ} (ha : 1/2 ≤ x) (hb : x ≤ 1/2+1) (t : ℝ) (m : ℕ) :
    Real.exp (2*m*centre t - 2*t*turn t) / ‖Gamma (coord (x+m) t)‖ ^ 4 ≤
      Real.exp 2 / low x ^ 4 := by
  have hl := low_pos ha
  have ht := loss_pos t
  have hp := base_pos t
  have he := (vertical_gamma ha hb t m).1
  have hg : 0 < ‖Gamma (coord (x+m) t)‖ := lt_of_lt_of_le (by positivity) he
  rw [sub_eq_add_neg, Real.exp_add, centre_exact, ← neg_mul, phase_exact,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 2*|t|/(1+|t|) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    _ = Real.exp (2*|t|/(1+|t|)) * (low x * loss t * base t^m)^4 := by ring
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr h)
      (pow_le_pow_left₀ (by positivity) he 4) (by positivity) (by positivity)

def pair (t u : ℝ) : ℂ := coord (u+centre t) (turn t)

theorem tilted_kernel {x : ℝ} (ha : 1/2 ≤ x) (hb : x ≤ 1/2+1)
    (t u a : ℝ) (m : ℕ) :
    ‖Complex.exp (coord (2*m+a) (2*t) * pair t u)‖ / ‖Gamma (coord (x+m) t)‖ ^ 4 ≤
      Real.exp ((2*m+a)*u + a * centre t) * (Real.exp 2 / low x ^ 4) := by
  unfold pair
  rw [Complex.norm_exp, mul_re, coord_re,coord_im,coord_re,coord_im]
  rw [show (2*(m:ℝ)+a)*(u+centre t) - 2*t*turn t =
    ((2*m+a)*u + a * centre t) + (2*m*centre t - 2*t*turn t) by ring,
    Real.exp_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (balanced ha hb t m) (by positivity)

end QV.Vertical
