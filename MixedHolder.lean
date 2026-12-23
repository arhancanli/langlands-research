import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Mixed

open Finset

variable {ι : Type*}

theorem weighted_cauchy (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i)^2 ≤
      (∑ i ∈ s, w i * a i^2) * ∑ i ∈ s, w i * b i^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem fourth_bound (s : Finset ι) (w r a z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * r i * (a i * z i))^4 ≤
      (∑ i ∈ s, w i * r i^2)^2 * (∑ i ∈ s, w i * a i^4) *
        ∑ i ∈ s, w i * z i^4 := by
  have hp := weighted_cauchy s w r (fun i => a i * z i) hw
  have hq := weighted_cauchy s w (fun i => a i^2) (fun i => z i^2) hw
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, mul_assoc]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) hp 2)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [mul_pow, ← mul_assoc]
  simpa only [pow_mul] using hq

theorem bound_on_trace (s : Finset ι) (w z : ι → ℝ) (r a : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, (w i : ℂ) * r i * (star (a i) * z i)‖^4 ≤
      (∑ i ∈ s, w i * ‖r i‖^2)^2 * (∑ i ∈ s, w i * ‖a i‖^4) *
        ∑ i ∈ s, w i * z i^4 := by
  have h := fourth_bound s w (fun i => ‖r i‖) (fun i => ‖a i‖) (fun i => |z i|) hw
  simp only [Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (norm_nonneg _) _ 4
  apply le_trans (norm_sum_le s _)
  exact le_of_eq (sum_congr rfl (fun i hi => by simp [abs_of_nonneg (hw i hi)]))

end QV.Mixed
