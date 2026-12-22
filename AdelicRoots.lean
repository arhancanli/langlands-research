import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Set.Function

noncomputable section
namespace QV.Adelic

open Finset

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharZero k]

/-- Equality after taking a tensor power can be cancelled in a coordinate
domain if the two functions agree and do not vanish at the identity. -/
theorem unique_root (e : R →+* k) {f g : R} {d : ℕ}
    (hd : d ≠ 0) (hn : e f ≠ 0) (hfg : e f = e g)
    (h : f ^ d = g ^ d) : f = g := by
  have hz := geom_sum₂_mul f g d
  rw [h, sub_self] at hz
  rcases mul_eq_zero.mp hz with hz|hz
  · have ht := congrArg e hz
    simp only [map_sum, map_mul, map_pow, ← hfg, map_zero, geom_sum₂_self] at ht
    exact ((mul_ne_zero (Nat.cast_ne_zero.mpr hd) (pow_ne_zero _ hn)) ht).elim
  · exact sub_eq_zero.mp hz

/-- A rational root of a character, normalized at the identity, obeys
the product identity. Apply to the coordinate ring of the product. -/
theorem cross_identity (e : R →+* k) {f g a b : R} {d : ℕ}
    (hd : d ≠ 0) (hf : e f = 1) (hg : e g = 1)
    (ha : e a = 1) (hb : e b = 1)
    (h : f ^ d * b ^ d = g ^ d * a ^ d) :
    f * b = g * a := by
  apply unique_root e hd
  · simp [hf, hb]
  · simp [hf, hb, hg, ha]
  · simpa only [mul_pow] using h

theorem injective_power_at_one (e : R →+* k) {d : ℕ} (hd : d ≠ 0) :
    Set.InjOn (fun x : R => x ^ d) {x | e x = 1} := by
  intro x hx y hy h
  change e x = 1 at hx
  change e y = 1 at hy
  exact unique_root e hd (by simp [hx]) (hx.trans hy.symm) h

end QV.Adelic
