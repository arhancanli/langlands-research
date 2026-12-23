import AngleWitness
import AngleSlice

noncomputable section
namespace QV.Angle

open Finset
variable {ι : Type*} {s : Finset ι} {w r : ι → ℝ}

theorem quadratic_detect (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, r i ≤ 1)
    (ha : 1 ≤ ∑ i ∈ s, w i*corr (r i))
    {i : ι} (hi : i ∈ s) (hp : 0 < w i) : r i=0 := by
  apply zero_forces s w r hw _ hi hp
  simpa using averaged_obstruction s w hw h1 r hr ht 1 (by norm_num) (by norm_num) ha

theorem many_singletons {z : ℂ} (hz : ‖z‖=1) (hzr : z.re ≤ -1/2)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, r i ≤ 1)
    (hx : ‖1-z‖/2 ≤ ∑ i ∈ s, w i * corr (r i)) :
    ∑ i ∈ s, (if r i=1 then w i else 0) < 1/2 := by
  let v := fun i => if r i=1 then w i else 0
  have h : ∑ i ∈ s, w i*corr (r i) ≤ ∑ i ∈ s, (w i - 7/24*v i) := by
    refine sum_le_sum fun i hi => ?_
    by_cases he : r i=1
    · simp only [v,he,ite_true]
      linarith only [mul_le_mul_of_nonneg_left corr_one.le (hw i hi)]
    · simpa only [v,ite_eq_right he,mul_zero,sub_zero,mul_one] using
        mul_le_mul_of_nonneg_left (corr_le_one _ (hr i hi) (ht i hi)) (hw i hi)
  rw [sum_sub_distrib,← mul_sum,h1] at h
  have hb : 41/24 < ‖1-z‖ := by
    by_contra! hbad
    have := pow_le_pow_left₀ (norm_nonneg _) hbad 2
    linarith [phase_distance z hz]
  change ∑ i ∈ s, v i < 1/2
  linarith

end QV.Angle
