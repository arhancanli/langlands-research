import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A longer zero detector in the family of sextic twists.
All lengths and costs are logarithmic, in base U. -/
noncomputable section
namespace QV.Density

def longLen (d : ℝ) : ℝ := 5 / (5-2*d^2)
def shortLen (a d : ℝ) : ℝ := (15*a+3*a*d)/(15*a-2*d^2)
def rate (d t : ℝ) : ℝ := 1 - 2*d*t/3
def invCost (r : ℝ) : ℝ := 1+5/6*max (r-1) 0
def sixCost (a n : ℝ) : ℝ := 1+a*max (3*n-1/2) 0

/-- The zero count exponent R is bounded by the ordinary moment of
order 2k and the second moment for the short inverse. -/
def Fits (d t r n k b : ℝ) : Prop :=
  k*invCost r + b - k*d*(r+n) ≤ (k+1)*rate d t
def Plain (d t r n : ℝ) : Prop :=
  invCost r - d*(r+n) + n ≤ rate d t
def Choice (a d t r n : ℝ) : Prop :=
  Fits d t r n 2 1 ∨ Plain d t r n ∨ Fits d t r n 3 (sixCost a n) ∨
    (n ≤ 1/8 ∧ Fits d t r n 4 1)

variable {a d t r n : ℝ}

theorem long_identity (hd : 0 ≤ d) (hb : d ≤ 5/6) :
    1 ≤ longLen d ∧ 5/6*(longLen d-1) = d*(d*longLen d/3) := by
  have hp : 0 < 5 - 2*d^2 := by nlinarith
  unfold longLen
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  field_simp
  ring

theorem short_identity (ha : 1 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 2/3) :
    1+d/5 ≤ shortLen a d ∧
    5/6*(shortLen a d-1) = d*(1/6 + d*shortLen a d/(9*a)) := by
  have ha' : 0 < a := by linarith
  have hp : 0 < 15*a-2*d^2 := by nlinarith
  unfold shortLen
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith only [mul_nonneg (sq_nonneg d) hd, sq_nonneg d]
  have hp2 : 0 < 15*a - d^2*2 := by linarith
  field_simp
  ring

theorem fourth_first (hd : 0 ≤ d) (hl : r+n ≥ t) (hr : r ≤ 1) :
    Fits d t r n 2 1 := by
  unfold Fits rate invCost
  rw [max_eq_right (by linarith : r-1 ≤ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hl hd]

theorem fourth_last (hb : d ≤ 5/6) (hr : 1 ≤ r) (hrt : r ≤ t)
    (hn : 5/6*(t-1) ≤ d*n) :
    Fits d t r n 2 1 := by
  unfold Fits rate invCost
  rw [max_eq_left (sub_nonneg.mpr hr)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hrt)]

theorem plain_small (hb : d ≤ 5/6) (hr : 1 ≤ r) (hrt : r ≤ t)
    (hn : 5/6*(t-1) + (1-d)*n ≤ d*t/3) : Plain d t r n := by
  unfold Plain rate invCost
  rw [max_eq_left (sub_nonneg.mpr hr)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hrt)]

theorem long_range (hd : 0 ≤ d) (hb : d ≤ 5/6)
    (hrt : r ≤ longLen d) (hl : longLen d ≤ r+n) :
    Fits d (longLen d) r n 2 1 ∨ Plain d (longLen d) r n := by
  rcases le_total r 1 with hr|hr
  · exact Or.inl (fourth_first hd hl hr)
  obtain ⟨_,he⟩ := long_identity hd hb
  rcases le_total n (d*longLen d/3) with hn|hn
  · apply Or.inr
    apply plain_small hb hr hrt
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1-d)]
  · exact Or.inl (fourth_last hb hr hrt (he.le.trans (mul_le_mul_of_nonneg_left hn hd)))

end QV.Density
