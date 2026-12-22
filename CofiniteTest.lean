import Mathlib.Algebra.Group.Basic

noncomputable section
namespace QV.Cofinite

/-! Uniform split tests. Squaring removes a choice of square
root of a common determinant. A polynomial identity on the
central scalars makes each of the normalized products trivial. -/

variable {H : Type*} [CommGroup H]

theorem scalar_products (a b D : H) (ha : a^2=D) (hb : b^2=D)
    (x y : H) (hx : x=a ∨ x=b) (hy : y=a ∨ y=b) :
    (x*y)^2 / D^2 = 1 := by
  have e : x^2=D := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have f : y^2=D := hy.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  rw [mul_pow,e,f,←sq,div_self']

theorem squared_test (x y D E q : H)
    (h : x^2/D^2 ≠ q^2*(y^2/E^2)) : x/D ≠ q*(y/E) := by
  intro e
  apply h
  rw [← div_pow,e,mul_pow,div_pow]

theorem separated {I : Type*} (z : I → H) (q : H)
    (h : ∀ i j, z i ≠ q^2 * z j)
    (a b : H) (ha : ∃ i, a^2 = z i) (hb : ∃ i, b^2 = z i) : a ≠ q*b := by
  obtain ⟨i,e⟩ := ha
  obtain ⟨j,f⟩ := hb
  intro same
  apply h i j
  rw [← e,← f,same,mul_pow]

theorem duplicated {I J : Type*} (z : I → H) (q : H)
    (h : ∀ i j, z i ≠ q * z j) (f : J → I) (i j : J) :
    z (f i) ≠ q * z (f j) := h _ _

theorem pair_complements (a b c d D : H) (ha : a*b=D) (hb : c*d=D) :
    (a*c/D)*(b*d/D)=1 ∧ (a*d/D)*(b*c/D)=1 := by
  constructor
  · rw [div_mul_div_comm,mul_mul_mul_comm,ha,hb,div_self']
  · rw [div_mul_div_comm,mul_mul_mul_comm,ha,mul_comm d c,hb,div_self']

theorem central_sign (x : H) (h : x^2 = 1) : x*x=1 := by rw [←sq,h]

end QV.Cofinite
