import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Every

variable {S : Type*} [CommRing S]

/-- Trace list identity for a common block of determinant a, and one other twist.
The coefficient ring may include characters of finite order. -/
theorem cross_term (A B x : S) :
    2*x*((A+B)*(A+x*B)) =
      x^2*(A+B)^2 + (A+x*B)^2 - (1-x)^2*A^2 := by
  ring

theorem dual_mixed (A B x y : S) (h : x*y=1) :
    2*((A+B)*(A+x*B)) =
      x*(A+B)^2 + y*(A+x*B)^2 + (2-x-y)*A^2 := by
  linear_combination -1 * y * cross_term A B x +
    (-2 * ((A+B)*(A+x*B)) + x * (A+B)^2 - (x-2)*A^2) * h

/-- The formula for a virtual difference with both orientations of the cross term. -/
theorem norm_expansion (R Y R' Y' a b : S) (h : a*b=1) :
    (R-a*Y')*(R'-b*Y) = R*R'+Y*Y'-b*(R*Y)-a*(R'*Y') := by
  linear_combination Y*Y'*h

theorem twice_difference (A B C a b x y : S) (ha : a*b=1) (hx : x*y=1) :
    let R := A+B
    let R' := b*A+C
    let Y := A+x*B
    let Y' := b*A+y*C
    2*((R-a*Y')*(R'-b*Y)) =
      2*(R*R'+Y*Y')-(x*b*R^2+y*b*Y^2+y*a*R'^2+x*a*Y'^2) +
        2*(x+y-2)*(A*(b*A)) := by
  dsimp
  linear_combination
    2 * norm_expansion (A+B) (A+x*B) (b*A+C) (b*A+y*C) a b ha -
    b * dual_mixed A B x y hx -
    a * dual_mixed (b*A) C y x ((mul_comm y x).trans hx) +
    ((x+y-2)*b*A^2)*ha

end QV.Every
