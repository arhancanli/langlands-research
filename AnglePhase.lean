import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace QV.Angle

open scoped ComplexConjugate

theorem complex_split (x y u : ℂ) (hu : ‖u‖ = 1) :
    ((x + u*conj x)*conj (y + u*conj y)).re +
    ((x - u*conj x)*conj (y - u*conj y)).re = 4*(x*conj y).re := by
  have h : u.re*u.re+u.im*u.im=1 := by
    simpa only [Complex.normSq_apply,hu,one_pow] using Complex.normSq_eq_norm_sq u
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  linear_combination 2*(x.re*y.re+x.im*y.im)*h

theorem norm_plus (x u : ℂ) (hu : ‖u‖ = 1) :
    ‖x+u*conj x‖^2 = 2*‖x‖^2 + 2*(conj u*x^2).re := by
  have h : u.re*u.re+u.im*u.im=1 := by
    simpa only [Complex.normSq_apply,hu,one_pow] using Complex.normSq_eq_norm_sq u
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  linear_combination (x.re^2+x.im^2)*h

theorem norm_minus (x u : ℂ) (hu : ‖u‖ = 1) :
    ‖x-u*conj x‖^2 = 2*‖x‖^2 - 2*(conj u*x^2).re := by
  simpa only [sub_eq_add_neg,map_neg,neg_mul,Complex.neg_re,mul_neg] using norm_plus x (-u) (by simp [hu])

theorem phase_distance (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖^2=2*(1-z.re) := by
  have h : z.re*z.re+z.im*z.im=1 := by
    simpa only [Complex.normSq_apply,hz,one_pow] using Complex.normSq_eq_norm_sq z
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im]
  linear_combination h

theorem phase_completion (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖^2 - ‖1-z‖^4/4 = z.im^2 := by
  rw [show ‖1-z‖^4=(‖1-z‖^2)^2 by ring,phase_distance z hz]
  have h : z.re*z.re+z.im*z.im=1 := by
    simpa only [Complex.normSq_apply,hz,one_pow] using Complex.normSq_eq_norm_sq z
  linear_combination -h

end QV.Angle
