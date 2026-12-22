import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

noncomputable section
namespace QV.Cofinite

/-! Polynomial part of Goel's two-plane determinant test. The
variables are power traces at any fixed good place. The endomorphism
term is multiplied by x so no inverse of x occurs in the identities. -/

variable {K : Type*} [CommRing K]

def mixed (x A B W : K) := (x+x^2)*(A+B)+2*x*W
def outer (x W : K) := 1+x+W
def scaledEnd (x A B W : K) := 2*x+x*(A+B)+(x+1)*W

theorem symmetric_expansion (x A B W : K) :
    (x*A+x^2*B+x*W) + (x^2*A+x*B+x*W) = mixed x A B W := by
  unfold mixed
  ring

theorem determinant_test (x A B W : K) :
    mixed x A B W + (1+x^2) * outer x W - (1+x) * scaledEnd x A B W =
    (1-x)*(1-x^2) := by
  unfold mixed outer scaledEnd
  ring

theorem character_terms (x : K) : (1-x)*(1-x^2) = 1 - x - x^2 + x^3 := by ring

theorem needed_pole (P Q U V E F c d : ℤ) (he : 0 ≤ E) (hf : 0 ≤ F)
    (order2 : c = 0 ∨ F = 1) (hc : c=0 ∨ c=1) (hd : 0≤d)
    (eq : P+Q+U+V-E-F = 1-c+d) :
    0<P ∨ 0<Q ∨ 0<U ∨ 0<V := by omega

theorem twist_exponents (u : ℤ) (h : 0 ≤ u) :
    0 ≤ u ∧ 0 ≤ 3*u ∧ 0 ≤ 5*u ∧ 0 ≤ 2*u ∧ 0 ≤ 4*u := by omega

theorem pole_rank_four (mixedOrder exteriorOrder : ℤ)
    (unit : mixedOrder=0) (decomp : exteriorOrder = 2+mixedOrder)
    (bound : exteriorOrder≤1) : False := by omega

theorem pole_rank_five (complementOrder standardOrder : ℤ)
    (unit : complementOrder=0) (decomp : standardOrder = 1+complementOrder)
    (cusp : standardOrder=0) : False := by omega

end QV.Cofinite
