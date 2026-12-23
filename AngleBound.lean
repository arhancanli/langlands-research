import AngleDirections

noncomputable section
namespace QV.Angle

open Finset Real
open scoped ComplexConjugate

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

theorem split_bound (a b u : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, ‖u i‖=1) :
    4*dot s w a b ≤
    √((2*mass s w a+2*signed s w a u)*(2*mass s w b+2*signed s w b u))+
    √((2*mass s w a-2*signed s w a u)*(2*mass s w b-2*signed s w b u)) := by
  rw [direction_dot s w a b u hu]
  apply le_trans (add_le_add (dot_bound s w (dir a u) (dir b u) hw)
    (dot_bound s w (dir a (-u)) (dir b (-u)) hw))
  rw [direction_mass s w a u hu,direction_mass s w b u hu,
    neg_direction s w a u hu,neg_direction s w b u hu]

theorem normalize_root (c r : ℝ) (hc : 0 ≤ c) :
    √(2*c*(2*c+2*(c*r)))=2*c*√(1+r) := by
  rw [show 2*c*(2*c+2*(c*r))=(2*c)^2*(1+r) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 2*c)]

theorem comparison (a b u : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, ‖u i‖=1)
    (c r : ℝ) (hc : 0 ≤ c) (ha : mass s w a=c) (hb : mass s w b=c)
    (h0 : signed s w a u = 0) (hr : signed s w b u = c*r) :
    dot s w a b ≤ c*corr r := by
  have h := split_bound s w a b u hw hu
  rw [ha,hb,h0,hr,mul_zero,add_zero,sub_zero,normalize_root c r hc,
    show 2*c-2*(c*r)=2*c+2*(c*(-r)) by ring,normalize_root c (-r) hc,
    ← sub_eq_add_neg] at h
  unfold corr
  linarith

end QV.Angle
