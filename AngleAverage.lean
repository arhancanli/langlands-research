import AngleCurve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace QV.Angle

open Finset Real
variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)

include hw h1

theorem mean_sq (x : ι → ℝ) :
    (∑ i ∈ s, w i * x i)^2 ≤ ∑ i ∈ s, w i * (x i)^2 := by
  have h : (∑ i ∈ s, w i * x i)^2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i)^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  simpa only [h1,one_mul] using h

omit hw in
theorem mean_sub (x : ι → ℝ) :
    ∑ i ∈ s, w i * (1-x i) = 1 - ∑ i ∈ s, w i*x i := by
  simp only [mul_sub,mul_one,sum_sub_distrib,h1]

variable (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, r i ≤ 1)
include hr ht

theorem mean_upper : ∑ i ∈ s, w i * r i ^ 2 ≤ 1 := by
  apply le_trans _ h1.le
  refine sum_le_sum fun i hi => ?_
  have hx := pow_le_pow_left₀ (hr i hi) (ht i hi) 2
  simpa using mul_le_mul_of_nonneg_left hx (hw i hi)

theorem mean_root :
    ∑ i ∈ s, w i * √(1-(r i)^2) ≤ √(1-∑ i ∈ s, w i*(r i)^2) := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans (mean_sq s w hw h1 (fun i => √(1-(r i)^2)))
  rw [← mean_sub s w h1 (fun i => (r i)^2)]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  have hx := pow_le_pow_left₀ (hr i hi) (ht i hi) 2
  rw [sq_sqrt (by linarith : 0 ≤ 1-(r i)^2)]

theorem corr_average :
    (∑ i ∈ s, w i*corr (r i))^2 ≤ (1+√(1-∑ i ∈ s, w i*(r i)^2))/2 := by
  apply le_trans (mean_sq s w hw h1 (fun i => corr (r i)))
  calc
    _ = (∑ i ∈ s, (w i+w i*√(1-(r i)^2)))/2 := by
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [corr_sq _ (hr i hi) (ht i hi)]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,h1]
      linarith [mean_root s w hw h1 r hr ht]

theorem averaged_obstruction (x : ℝ) (hp : 0 ≤ x)
    (hq : 1/2 ≤ x^2)
    (hx : x ≤ ∑ i ∈ s, w i * corr (r i)) :
    ∑ i ∈ s, w i * (r i)^2 ≤ 4*x^2*(1-x^2) :=
  curve_test x _ (mean_upper s w hw h1 r hr ht) hq
    ((pow_le_pow_left₀ hp hx 2).trans (corr_average s w hw h1 r hr ht))

end QV.Angle
