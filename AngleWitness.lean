import AnglePhase
import AngleAverage
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Angle

open Finset Real
open scoped ComplexConjugate

theorem expand (z a b : ℂ) (hz : ‖z‖ = 1) :
    ‖z*a+(1-z)*b‖^2 =
    ‖a‖^2 + ‖1-z‖^2*‖b‖^2 - 2*((1-z)*a*conj b).re := by
  have ht : z.re*z.re+z.im*z.im=1 := by
    simpa only [Complex.normSq_apply,hz,one_pow] using Complex.normSq_eq_norm_sq z
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linear_combination (a.re^2+a.im^2-2*a.re*b.re-2*a.im*b.im)*ht

theorem normalize_phase (z : ℂ) (hz : z ≠ 1) :
    0 < ‖1-z‖ ∧ ‖(1-z)/(‖1-z‖:ℂ)‖ = 1 := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  refine ⟨p,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']

theorem rotate (z x y : ℂ) (hz : z ≠ 1) :
    ((1-z)*x*conj y).re =
    ‖1-z‖ * (((1-z)/(‖1-z‖:ℂ))*x*conj y).re := by
  have hp : (‖1-z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normalize_phase z hz).1.ne'
  rw [← Complex.re_ofReal_mul]
  congr 1
  field_simp

theorem average_identity (s t : ℝ) (ht : 0<t)
    (h : (1:ℝ) = 1+t^2-2*(t*s)) : s=t/2 := by
  have h1 : t*(s-t/2)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ht.ne')

variable {ι : Type*} {s : Finset ι} {w r : ι → ℝ}

theorem determinant_obstruction {z : ℂ}
    (hz : ‖z‖=1) (hneg : z.re ≤ 0)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, r i ≤ 1)
    (hx : ‖1-z‖/2 ≤ ∑ i ∈ s, w i * corr (r i)) :
    ∑ i ∈ s, w i * (r i)^2 ≤ z.im^2 := by
  have hq : 1/2 ≤ (‖1-z‖/2)^2 := by nlinarith [phase_distance z hz]
  apply le_trans (averaged_obstruction s w hw h1 r hr ht _ (by positivity) hq hx)
  rw [← phase_completion z hz]
  exact le_of_eq (by ring)

end QV.Angle
