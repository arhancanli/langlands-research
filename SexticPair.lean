import SexticMatrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Group

noncomputable section
namespace QV.Sextic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Four exterior square equations for a plane and a four.
The last two have been scaled by the determinant of the four,
including the extra square of the twist on the last row. -/
theorem cancel_four (x r : R) (e U N P : M) :
    (e + x^2 • U + x • N) - x • (e + U + N) +
      x • (((x^2*r) • e + U + x • P) - x • (r • e + U + P)) =
        ((1-x)*(1-x^2*r)) • e := by
  module

theorem pair_constraint (x r : R) (e U N P : M) (he : Separates R e)
    (s : e + U + N = 0)
    (t : e + x^2 • U + x • N = 0)
    (s' : r • e + U + P = 0)
    (t' : (x^2*r) • e + U + x • P = 0) :
    (1-x)*(1-x^2*r) = 0 := by
  apply he
  rw [← cancel_four x r e U N P, s, t, s', t']
  simp

theorem no_pair_shift {T : Type*} [CommRing T] (φ : R →+* T) (x r : R)
    (hr : φ r = 0) (hx : φ x ≠ 1) (e U N P : M) (he : Detects φ e)
    (s : e + U + N = 0) (t : e + x^2 • U + x • N = 0)
    (s' : r • e + U + P = 0) (t' : (x^2*r) • e + U + x • P = 0) :
    False := by
  have h := he ((1-x)*(1-x^2*r)) (by
    rw [← cancel_four x r e U N P, s, t, s', t']
    simp)
  simp [hr] at h
  exact hx (sub_eq_zero.mp h).symm

theorem power_modulus {G : Type*} [CommGroup G] (a b : G) :
    (a*b)^2 / a^6 = (b / a^2)^2 := by
  rw [mul_comm a b, mul_pow, div_pow]
  simp only [div_eq_mul_inv]
  group

theorem pair_ratio {G : Type*} [CommGroup G] (a b : G) :
    (a * b) / a^3 = b / a^2 := by
  rw [mul_comm a b]
  simp only [div_eq_mul_inv]
  group


end QV.Sextic
