import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Basic

noncomputable section
namespace QV.Cofinite

/-! Equal determinant forces a unique pairing of four distinct
integral labels. The mixed jumps are nonzero and regular,
and reflecting the original quartet preserves them as a set. -/

def mixedJump (a b c d : ℤ) (x : Bool × Bool) :=
  (if x.1 then b else a) + (if x.2 then d else c) - (a+b)

theorem endpoint_pairing (a b c d : ℤ) (h₁ : a<b) (h₂ : b<c) (h₃ : c<d) :
    a+b ≠ c+d ∧ a+c ≠ b+d := by omega

theorem minmax (a b c d : ℤ) (e : a+b=c+d)
    (ne : a≠c) : (a<c ∧ d<b) ∨ (c<a ∧ b<d) := by omega

theorem distinct_mixed (a b c d : ℤ) (h₁ : a<b) (h₂ : c<d)
    (e : a+b=c+d) (ne : a≠c) :
    Function.Injective (mixedJump a b c d) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [mixedJump] at h ⊢ <;> omega

theorem nonzero_mixed (a b c d : ℤ) (h₁ : a<b) (h₂ : c<d)
    (e : a+b=c+d) (ne : a≠c) (x : Bool × Bool) : mixedJump a b c d x ≠ 0 := by
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> simp [mixedJump] <;> omega

theorem opposite_mixed (a b c d : ℤ) (e : a+b=c+d) (i j : Bool) :
    mixedJump a b c d (!i,!j) = -mixedJump a b c d (i,j) := by
  cases i <;> cases j <;> simp [mixedJump] <;> omega

theorem replace_planes (a b c d : ℤ) (e : a+b=c+d) (i j : Bool) :
    mixedJump c d a b (j,i) = mixedJump a b c d (i,j) := by
  cases i <;> cases j <;> simp [mixedJump] <;> omega

theorem reflected_mixed (a b c d w : ℤ) (i j : Bool) :
    mixedJump (w-b) (w-a) (w-d) (w-c) (!i,!j) = -mixedJump a b c d (i,j) := by
  cases i <;> cases j <;> simp [mixedJump] <;> omega

end QV.Cofinite
