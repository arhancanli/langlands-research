import EveryIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

noncomputable section
namespace QV.Every

variable {S : Type*} [CommRing S]

/-- D is the pole order minus the pole order after twisting by x.
Only values on known combinations are needed. -/
theorem inverse_test (D : S →+ ℚ) (x y U : S)
    (h : D U = 1) (h' : D (x*U) ≤ 0) (h'' : D (y*U) = -1) :
    D ((x+y-2)*U) ≤ -3 := by
  rw [sub_mul, add_mul, two_mul, map_sub, map_add, map_add, h, h'']
  linarith

theorem negative_order (D : S →+ ℚ) (U V F G : S)
    (hu : D U = 1) (hv : D V = 1) (hf : D F = 0) (hg : D G ≤ -3) :
    D (2*(U+V)-F+2*G) ≤ -2 := by
  simp only [two_mul, map_add, map_sub, hu, hv, hf]
  linarith

/-- The analytic input on twisted squares is needed only on their sum.
For the sign of the final term the unshifted and two shifted values suffice. -/
theorem impossible_order (D : S →+ ℚ) (A B C a b x y : S)
    (ha : a*b=1) (hx : x*y=1)
    (hA : D (A*(b*A)) = 1)
    (hAx : D (x*(A*(b*A))) ≤ 0)
    (hAy : D (y*(A*(b*A))) = -1)
    (hR : D ((A+B)*(b*A+C)) = 1)
    (hY : D ((A+x*B)*(b*A+y*C)) = 1)
    (hz : D (x*b*(A+B)^2+y*b*(A+x*B)^2+y*a*(b*A+C)^2+x*a*(b*A+y*C)^2) = 0)
    (hpos : 0 ≤ D (((A+B)-a*(b*A+y*C))*((b*A+C)-b*(A+x*B)))) : False := by
  have e := twice_difference A B C a b x y ha hx
  dsimp only at e
  have hn := negative_order D _ _ _ _ hR hY hz
    (inverse_test D x y _ hA hAx hAy)
  rw [mul_assoc 2 (x+y-2)] at e
  rw [← e, two_mul, map_add] at hn
  linarith

/-- A nontrivial twist of a strong constituent supplies all three values. -/
theorem order_values (x y : S) (h : x*y=1) (hx : x≠1)
    (o : S → ℚ) (ho : o 1 = 1) (hx0 : o x = 0) (hy0 : o y = 0)
    (hpos : 0 ≤ o (x*x)) :
    o 1 - o (x*1) = 1 ∧ o x - o (x*x) ≤ 0 ∧ o y - o (x*y) = -1 ∧ y≠1 := by
  refine ⟨by simp [ho, hx0], by linarith, by rw [hy0,h,ho]; norm_num, ?_⟩
  intro hy
  apply hx
  simpa only [hy, mul_one] using h

end QV.Every
