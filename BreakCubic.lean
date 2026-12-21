import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two cubic characters and the local norm in coordinates.
The last two congruences are identities over the ring modulo 49. -/

namespace QV.Breaks

instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev k := ZMod 7

def exponent (e a b : k) := 3 * (b - 4*a^2 + e*a)

theorem two_inverse : (4 : k) * 2 = 1 := by decide

theorem char_add (e a b x y : k) :
    exponent e (a+x) (b+y+a*x) = exponent e a b + exponent e x y := by
  unfold exponent
  linear_combination -3*a*x*two_inverse

theorem char_base (e : k) : exponent e 0 0 = 0 := by simp [exponent]

theorem char_last (e : k) : exponent e 0 1 = 3 := by simp [exponent]

theorem orbit_coeff {e d t : k} (ht : t^3 = 1)
    (h : ∀ a b, exponent e (t*a) (t^2*b) = exponent d a b) :
    t = 1 ∧ e = d := by
  have h3 : (3 : k) ≠ 0 := by decide
  have h2 : t^2 = 1 := by
    have he := h 0 1
    simp only [exponent,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      sub_zero,add_zero,mul_one] at he
    exact mul_left_cancel₀ h3 (he.trans (mul_one _).symm)
  have h1 : t = 1 := by simpa [pow_succ t 2,h2] using ht
  have he := h 1 0
  simp only [h1,mul_zero,exponent,mul_one] at he
  exact ⟨h1,add_left_cancel (mul_left_cancel₀ h3 he)⟩

theorem disjoint_cubic {t : k} (h : t^3 = 1) :
    ¬ ∀ a b, exponent 1 (t*a) (t^2*b) = exponent (-1) a b := by
  intro he
  exact (by decide : (1:k) ≠ -1) (orbit_coeff h he).2

def multMatrix {R : Type*} [CommRing R] (x y w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![x,7*w,7*y; y,x,7*w; w,y,x]

theorem trace_cubic {R : Type*} [CommRing R] (x y w : R) :
    (multMatrix x y w).trace = 3*x := by
  simp [Matrix.trace,Fin.sum_univ_succ,multMatrix]
  ring

theorem norm_cubic {R : Type*} [CommRing R] (x y w : R) :
    (multMatrix x y w).det = x^3 + 7*y^3 + 49*w^3 - 21*x*y*w := by
  simp [Matrix.det_fin_three,multMatrix]
  ring

theorem norm_cubic_mod (r a b c : ZMod 49) :
    (multMatrix (r*(1+7*c)) (r*a) (r*b)).det =
      r^3 * (1+7*(3*c + a^3 - 3*a*b)) := by
  rw [norm_cubic]
  have h : (49 : ZMod 49) = 0 := by decide
  linear_combination (r^3 * (3*c^2 + 7*c^3 + b^3 - 3*c*a*b))*h

theorem norm_deep_mod (x y w : ZMod 49) :
    (multMatrix (1+49*x) (7*y) (7*w)).det = 1 := by
  rw [norm_cubic]
  have h : (49 : ZMod 49) = 0 := by decide
  rw [h, zero_mul, add_zero]
  linear_combination (49*y^3 - 21*y*w)*h

end QV.Breaks
