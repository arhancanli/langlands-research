import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Tower3

/-! Discriminant for a monic cubic with constant term -1.
These two identities hold integrally, before reduction. -/
variable {R : Type*} [CommRing R]

def disc (a b : R) : R := a^2*b^2 - 4*a^3 - 4*b^3 + 18*a*b - 27

theorem triple_relation (a b : R) :
    (a*b-9)^2 - 4*(a^2-3*b)*(b^2-3*a) = -3*disc a b := by
  unfold disc
  ring

theorem double_relation (a b : R) :
    let u := a*b-9
    let v := 2*(a^2-3*b)
    a*u^2*v - 2*u^3 - v^3 = (2*a^3-54)*disc a b := by
  dsimp [disc]
  ring

theorem double_equation (a b : R) (zero : disc a b = 0) :
    let u := a*b-9
    let v := 2*(a^2-3*b)
    a*u^2*v = 2*u^3 + v^3 := by
  dsimp only
  have h := double_relation a b
  dsimp only at h
  rw [zero, mul_zero, sub_eq_zero, sub_eq_iff_eq_add'] at h
  exact h

theorem repeated_vanishes (x y a b : R) (det : x*x*y = 1)
    (ha : a = 2*x+y) (hb : b = x*x+2*x*y) : disc a b = 0 := by
  rw [ha,hb,disc]
  linear_combination (4*y^3-4*x^3-12*x*y^2-15*x^2*y+27)*det

end QV.Tower3
