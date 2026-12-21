import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Ring

/-! The finite sum in the exact half-depth case of the mixed difference.
No nondegeneracy or restrictions on the characteristic are needed here. -/
namespace QV.PrimeTest
open Finset

variable {V K : Type*} [AddCommGroup V] [Fintype V] [Field K]

def translated (W : V → K) (B : V → V → K) (z : V) := ∑ x, W x * B x z

theorem translate (W : V → K) (B : V → V → K)
    (h : ∀ x y, W (x+y) = W x * W y * B x y) (z : V) :
    translated W B z * W z = ∑ x, W x := by
  rw [translated,sum_mul]
  trans ∑ x, W (x+z)
  · exact sum_congr rfl fun x _ => by rw [h]; ring
  · exact Equiv.sum_comp (Equiv.addRight z) W

theorem mixed (W : V → K) (B : V → V → K)
    (h : ∀ x y, W (x+y) = W x * W y * B x y)
    (hw : ∀ x, W x ≠ 0) (z w : V) :
    translated W B (z+w) * (∑ x, W x) * B z w =
      translated W B z * translated W B w := by
  apply mul_right_cancel₀ (mul_ne_zero (hw z) (hw w))
  calc
    _ = (translated W B (z+w) * W (z+w)) * ∑ x, W x := by rw [h]; ring
    _ = (translated W B z * W z) * (translated W B w * W w) := by
      rw [translate W B h,translate W B h,translate W B h]
    _ = _ := by ring

theorem cross_detect (W : V → K) (B : V → V → K)
    (h : ∀ x y, W (x+y) = W x * W y * B x y)
    (hw : ∀ x, W x ≠ 0) (ht : ∑ x, W x ≠ 0)
    (z w : V) (he : translated W B (z+w) * (∑ x, W x) =
      translated W B z * translated W B w) :
    B z w = 1 := by
  have hn : translated W B (z+w) ≠ 0 := by
    intro hh
    have h0 := translate W B h (z+w)
    rw [hh,zero_mul] at h0
    exact ht h0.symm
  apply mul_left_cancel₀ (mul_ne_zero hn ht)
  rw [mixed W B h hw,mul_one,he]

end QV.PrimeTest
