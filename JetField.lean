import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Jet

/-! The characteristic-two quadratic cut out on the projective flag line.
A nonzero trace-zero coadjoint class is described by the two entries b,c. -/
variable {K : Type*} [Field K] [CharP K 2]

def isotropic (b c x y : K) : Prop := c * x^2 + b * y^2 = 0
def flag (b c : K) : Prop := ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ isotropic b c x y

private lemma sign (a : K) : a + a = 0 := by
  have z : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [← two_mul, z, zero_mul]

theorem flag_iff_square (b c : K) : flag b c ↔ ∃ r : K, b*c = r^2 := by
  constructor
  · rintro ⟨x,y,h,m⟩
    unfold isotropic at m
    by_cases hx : x = 0
    · have hy := h.resolve_left (not_not.mpr hx)
      have hb : b = 0 := by
        simp [hx,hy] at m
        exact m
      exact ⟨0,by simp [hb]⟩
    refine ⟨b*y/x, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ hx)]
    linear_combination b * m - sign (b^2*y^2)
  · rintro ⟨r,hr⟩
    by_cases hb : b = 0
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [isotropic,hb]⟩
    refine ⟨b,r,Or.inl hb,?_⟩
    unfold isotropic
    rw [← hr]
    linear_combination sign (b^2*c)

omit [CharP K 2] in
theorem simultaneous_jet (b c u v x y : K)
    (h : x ≠ 0 ∨ y ≠ 0) (q : isotropic b c x y)
    (j : isotropic u v x y) : b*v = c*u := by
  unfold isotropic at *
  rcases h with hx|hy
  · apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    linear_combination b*j - u*q
  · apply mul_right_cancel₀ (pow_ne_zero 2 hy)
    linear_combination v*q - c*j

theorem zero_derivative_iff_rational_flag (D : K → K)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c)
    (basis : ∀ t, D t = 0 ↔ ∃ r, t = r^2) (b c : K) :
    b * D c = c * D b ↔ flag b c := by
  rw [flag_iff_square, ← basis, prod, mul_comm (D b)]
  constructor
  · intro h
    rw [h]
    exact sign _
  · intro h
    exact add_left_cancel (h.trans (sign _).symm)

omit [CharP K 2] in
theorem detects_over_closure {E : Type*} [Field E]
    (i : K →+* E) (b c u v : K) (h : b*v ≠ c*u) (x y : E)
    (a : x ≠ 0 ∨ y ≠ 0) (q : isotropic (i b) (i c) x y) :
    ¬ isotropic (i u) (i v) x y := by
  intro j
  have hi : i (b*v-c*u) = 0 := by
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    exact simultaneous_jet _ _ _ _ _ _ a q j
  have one := congrArg i (mul_inv_cancel₀ (sub_ne_zero.mpr h))
  rw [map_mul, hi, zero_mul, map_one] at one
  exact zero_ne_one one

end QV.Jet
