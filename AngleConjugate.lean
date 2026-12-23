import AnglePhase
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Angle

/-- Two distinct points on the unit circle other than one give independent
real equations. The common solution is the equality case of Cauchy. -/
theorem unit_chord (z : ℂ) (hz : ‖z‖=1) :
    z.im^2 = (1-z.re)*(1+z.re) := by
  have h : z.re*z.re+z.im*z.im=1 := by
    simpa only [Complex.normSq_apply,hz,one_pow] using Complex.normSq_eq_norm_sq z
  nlinarith

theorem unit_real (z : ℂ) (hz : ‖z‖=1) (hne : z ≠ 1) : 1-z.re ≠ 0 := by
  intro h
  have v := unit_chord z hz
  rw [h,zero_mul] at v
  apply hne
  exact Complex.ext (sub_eq_zero.mp h).symm (sq_eq_zero_iff.mp v)

theorem different_chords (z v : ℂ) (hz : ‖z‖=1) (hv : ‖v‖=1)
    (hz0 : z ≠ 1) (hv0 : v ≠ 1) (hne : z ≠ v) :
    (1-z.re)*v.im-(1-v.re)*z.im ≠ 0 := by
  intro hd
  have h1 := sub_eq_zero.mp hd
  have hh := congrArg (fun x : ℝ => x^2) h1
  rw [mul_pow,mul_pow,unit_chord z hz,unit_chord v hv] at hh
  have zero : (1-z.re)*(1-v.re)*(v.re-z.re) = 0 := by
    linear_combination hh/2
  have e : z.re=v.re :=
    (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left
      (mul_ne_zero (unit_real z hz hz0) (unit_real v hv hv0)))).symm
  rw [← e] at h1
  exact hne (Complex.ext e (mul_left_cancel₀ (unit_real z hz hz0) h1.symm))

theorem two_equations (z v f : ℂ)
    (hz : ‖z‖=1) (hv : ‖v‖=1) (hz0 : z ≠ 1) (hv0 : v ≠ 1) (hne : z ≠ v)
    (h : ((1-z)*f).re=1-z.re) (h' : ((1-v)*f).re=1-v.re) : f=1 := by
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at h h'
  have ne := different_chords z v hz hv hz0 hv0 hne
  have him : ((1-z.re)*v.im-(1-v.re)*z.im)*f.im = 0 := by
    linear_combination (1-z.re)*h'-(1-v.re)*h
  have h0 := (mul_eq_zero.mp him).resolve_left ne
  rw [h0,mul_zero,sub_zero] at h
  have h1 : f.re = 1 := mul_left_cancel₀ (unit_real z hz hz0) (h.trans (mul_one _).symm)
  exact Complex.ext h1 h0

end QV.Angle
