import MixedFamily
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Mixed

open Finset
open scoped ComplexConjugate

/-- A reciprocal pair has square norm equal to one plus the adjoint trace. -/
theorem adjoint (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : conj (x+y) = x⁻¹ + y⁻¹) :
    (‖x+y‖^2:ℝ) = (1+(1+x/y+y/x):ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,h]
  field_simp
  ring

theorem plane_fourth (z t : ℂ) (h : (‖z‖^2:ℝ) = (1+t:ℂ)) :
    ‖z‖^4 ≤ 2*(1+‖t‖^2) := by
  have k := congrArg norm h
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at k
  have r := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (1:ℂ) t) 2
  rw [norm_one,← k] at r
  nlinarith only [r,sq_nonneg (1-‖t‖)]

variable {ι : Type*}

/-- A finite family of local degree counts covering all powers. -/
theorem covering {κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (z : ι → ℂ) (H : κ → ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, 1 ≤ ∑ j ∈ t, H j i) :
    fourth s w (fun i => ‖z i‖) ≤
    ∑ j ∈ t, fourth s (fun i => w i * H j i) (fun i => ‖z i‖) := by
  unfold fourth
  rw [sum_comm (s := t)]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem witness_bound (s : Finset ι) (w H : ι → ℝ) (r b : ι → ℂ) (d e : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hH : ∀ i ∈ s, 0 ≤ H i ∧ H i ≤ e)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ d) :
    mass s (fun i => w i * H i) (r*b) ≤ (e*d^2)*mass s w r := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Pi.mul_apply, norm_mul, mul_pow]
  have he : H i * ‖b i‖^2 ≤ e*d^2 := by
    obtain ⟨h,he'⟩ := hH i hi
    exact mul_le_mul he' (pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2)
      (sq_nonneg _) (h.trans he')
  convert mul_le_mul_of_nonneg_right he (mul_nonneg (hw i hi) (sq_nonneg ‖r i‖)) using 1; ring

end QV.Mixed
