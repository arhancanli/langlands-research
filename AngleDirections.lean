import AnglePhase
import AngleCurve

noncomputable section
namespace QV.Angle

open Finset Real
open scoped ComplexConjugate

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

def dot (a b : ι → ℂ) := ∑ i ∈ s, w i*(a i*conj (b i)).re
def mass (a : ι → ℂ) := ∑ i ∈ s, w i*‖a i‖^2
def signed (a u : ι → ℂ) := ∑ i ∈ s, w i*(conj (u i)*(a i)^2).re

def dir (a u : ι → ℂ) : ι → ℂ := fun i => a i + u i * conj (a i)

theorem direction_dot (a b u : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖=1) :
    4*dot s w a b = dot s w (dir a u) (dir b u)+dot s w (dir a (-u)) (dir b (-u)) := by
  unfold dot
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_left_comm,← mul_add]
  simpa only [dir,Pi.neg_apply,neg_mul,sub_eq_add_neg] using
    congrArg (w i * ·) (complex_split (a i) (b i) (u i) (hu i hi)).symm

theorem direction_mass (a u : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖=1) :
    mass s w (dir a u) = 2*mass s w a+2*signed s w a u := by
  unfold mass signed
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [dir,norm_plus (a i) (u i) (hu i hi)]
  ring

theorem neg_direction (a u : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖=1) :
    mass s w (dir a (-u)) = 2*mass s w a-2*signed s w a u := by
  unfold mass signed
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [dir,Pi.neg_apply,neg_mul,← sub_eq_add_neg,norm_minus (a i) (u i) (hu i hi)]
  ring

theorem dot_bound (a b : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    dot s w a b ≤ √(mass s w a * mass s w b) := by
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (a i*conj (b i))) 2
  rw [sq_abs,norm_mul,RCLike.norm_conj,mul_pow] at h
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (w i)) using 1 <;> ring

end QV.Angle
