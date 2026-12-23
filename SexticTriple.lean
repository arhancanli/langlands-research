import SexticMatrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Group

noncomputable section
namespace QV.Sextic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def cubeRow (r x : R) (e U V : M) : M :=
  (1+x^3*r) • e + x • U + (x^2*r) • V

def endChange (x : R) (U V : M) : M :=
  (x^2-x) • U + (1-x) • V

/-- Two cube equations joined to the difference of endomorphism lists,
with the latter multiplied by x. -/
theorem cube_cancellation (r x : R) (e U V : M) :
    (x^3*r+x) • cubeRow r 1 e U V - (x*r+1) • cubeRow r x e U V
      - (x*r) • endChange x U V = ((1-x)*(x^3*r^2-1)) • e := by
  unfold cubeRow endChange
  module

theorem triple_constraint (r x : R) (e U V : M) (he : Separates R e)
    (s : cubeRow r 1 e U V = 0) (t : cubeRow r x e U V = 0)
    (d : endChange x U V = 0) : (1-x)*(x^3*r^2-1) = 0 := by
  apply he
  rw [← cube_cancellation r x e U V, s, t, d]
  simp

theorem no_triple_shift {T : Type*} [CommRing T] (φ : R →+* T)
    (r x : R) (hr : φ r = 0) (hx : φ x ≠ 1)
    (e U V : M) (he : Detects φ e)
    (s : cubeRow r 1 e U V = 0) (t : cubeRow r x e U V = 0)
    (d : endChange x U V = 0) : False := by
  have h := he ((1-x)*(x^3*r^2-1)) (by
    rw [← cube_cancellation r x e U V, s, t, d]
    simp)
  simp [hr] at h
  exact hx (sub_eq_zero.mp h)

/-- The normalized central characters of the two cubes. -/
theorem cube_multipliers {G : Type*} [CommGroup G] (a b x : G) :
    a*b / a^2 = b/a ∧ a*(x^3*b) / a^2 = x^3*(b/a) := by
  constructor
  · rw [mul_comm a b]
    simp only [div_eq_mul_inv]
    group
  · rw [mul_comm a (x^3*b)]
    simp only [div_eq_mul_inv]
    group

theorem two_triples {G : Type*} [CommGroup G] (a b : G) :
    (a * b)^3 / a^6 = (b / a)^3 := by
  rw [mul_comm a b, mul_pow, div_pow]
  simp only [div_eq_mul_inv]
  group


end QV.Sextic
