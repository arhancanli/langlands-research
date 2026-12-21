import NormPower

/-! Closed exponents from the powered detector. -/
noncomputable section
namespace QV.NormPowerRate
open QV.NormDetector QV.NormChoice QV.NormPower
variable {b h d l : ℝ}

theorem base (hb : 0 < b) (hd : 0 < d) (hu : d < 1) :
    0 < b/(2-d) ∧ b/(2-d) ≤ b ∧ b ≤ 2*(b/(2-d)) := by
  have hp : 0 < 2-d := by linarith
  rw [div_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hp]
  exact ⟨div_pos hb hp, by nlinarith, by nlinarith⟩

theorem plateau (hb : 0 < b) (hd : 0 < d) (hu : d < 1) (h : ℝ) :
    rate (fun z => max b z) (b/(2-d)) h d = top (b/(2-d)) h * (1-d) := by
  obtain ⟨_,ha,hc⟩ := base hb hd hu
  have ht : 2*(b/(2-d)) ≤ top (b/(2-d)) h := le_max_left _ _
  have he := div_mul_cancel₀ b (by linarith : 2-d ≠ 0)
  dsimp only [rate]
  rw [max_eq_left ha,max_eq_right (hc.trans ht),max_eq_right]
  · ring
  · linarith only [he, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu.le)]

theorem better (hb : 0 < b) (hd : 0 < d) (hu : d < 1) (hh : b < h)
    (hs : h*(1-d) < b) :
    rate (fun z => max b z) (b/(2-d)) h d < (b+max b h)/(2-d)*(1-d) := by
  rw [plateau hb hd hu,max_eq_right hh.le]
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hu)
  unfold top
  have hp : 0 < 2-d := by linarith
  rw [max_lt_iff,← mul_div_assoc,div_lt_div_iff_of_pos_right hp,lt_div_iff₀ hp]
  constructor <;> linarith

theorem high_fixed (hl : 3 ≤ l) (hh : 2 ≤ h) : fixedCost l h = h := by
  have hp : 0 < l := by linarith
  unfold fixedCost
  rw [max_eq_right (by linarith : 1 ≤ h)]
  apply max_eq_left
  rw [max_le_iff]
  have he : 0 ≤ (l-3)*(h-1) := mul_nonneg (by linarith) (by linarith)
  constructor
  · field_simp
    nlinarith
  · field_simp
    linarith

theorem high_rate (hl : 3 ≤ l) (hh : 4 ≤ h) (hu : d ≤ 1) :
    rate (fixedCost l) 2 h d = h*(1-d) := by
  have ht : top 2 h = h := max_eq_right (by linarith)
  rw [rate,ht,high_fixed hl (le_refl _),high_fixed hl (by linarith : 2 ≤ h),max_eq_right]
  · ring
  · linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ h by linarith) (sub_nonneg.mpr hu)]

theorem high_all (hb : b ≤ 2) (hh : 4 ≤ h) (hu : d ≤ 1) :
    rate (fun z => max b z) 2 h d = h*(1-d) := by
  have ht : top 2 h = h := max_eq_right (by linarith)
  dsimp only [rate]
  rw [ht,max_eq_right hb,max_eq_right (by linarith : b ≤ h),max_eq_right]
  · ring
  · linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ h by linarith) (sub_nonneg.mpr hu)]

theorem five_example : rate (fixedCost 6) (5/4) (5/2) (2/3) = 5/6 := by
  norm_num [rate,top,fixedCost,max_def]

theorem ten_example : rate (fixedCost 6) 2 5 (5/6) = 5/6 := by
  norm_num [rate,top,fixedCost,max_def]

end QV.NormPowerRate
