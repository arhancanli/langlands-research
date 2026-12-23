import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic

noncomputable section
namespace QV.Cubic

open Function Finset

variable {X : Type*} [CommGroup X]

def reflect (r t : X) := (r*t)⁻¹

theorem double_reflect (r : X) : Involutive (reflect r) := by
  intro t
  simp [reflect,mul_comm]

theorem fixed_character (r t : X) : reflect r t = t ↔ r*t^2=1 := by
  rw [reflect,inv_eq_iff_mul_eq_one, pow_two, ← mul_assoc]

theorem exceptional_dual (r t : X) :
    r * (reflect r t)^2 = (r*t^2)⁻¹ := by
  unfold reflect
  rw [inv_pow,mul_pow,mul_inv_rev]
  simp [pow_two,mul_assoc,mul_comm]

theorem difference_square (r y t : X) (hy : reflect r y = y) :
    reflect r t = t ↔ (t/y)^2=1 := by
  rw [fixed_character,div_pow,div_eq_one]
  have h := (fixed_character _ _).mp hy
  constructor
  · exact fun ht => mul_left_cancel (ht.trans h.symm)
  · intro ht
    rwa [ht]

theorem fixed_fiber (r y : X) (hy : reflect r y = y) :
    ∀ t, reflect r t = t ↔ ∃ s, s^2=1 ∧ t=y*s := by
  intro t
  rw [difference_square _ _ _ hy]
  constructor
  · exact fun h => ⟨t/y,h,by simp⟩
  rintro ⟨s,hs,rfl⟩
  simpa [mul_comm] using hs

theorem nonfixed_iff (r t : X) : reflect r t ≠ t ↔ r*t^2≠1 :=
  not_congr (fixed_character r t)

end QV.Cubic
