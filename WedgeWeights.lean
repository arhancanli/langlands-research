import Mathlib.Data.Int.Basic

noncomputable section
namespace QV.Exterior

/-! For a strictly ordered quartet the only possible collision
of pair sums is equality of the outer and inner pairs. The
indices below keep the summands separate. -/

inductive Pair where
  | ab | ac | ad | bc | bd | cd
  deriving DecidableEq

open Pair
def pairSum (a b c d : ℤ) : Pair → ℤ
  | ab => a+b
  | ac => a+c
  | ad => a+d
  | bc => b+c
  | bd => b+d
  | cd => c+d

def other : Pair → Pair
  | ab => cd
  | ac => bd
  | ad => bc
  | bc => ad
  | bd => ac
  | cd => ab

theorem other_other (x : Pair) : other (other x) = x := by cases x <;> rfl

theorem paired (a b c d : ℤ) (x : Pair) :
    pairSum a b c d x + pairSum a b c d (other x) = a+b+c+d := by
  cases x <;> simp [other,pairSum] <;> omega

theorem regular_square (a b c d : ℤ) (ab' : a<b) (bc' : b<c) (cd' : c<d) :
    Function.Injective (pairSum a b c d) ↔ b-a ≠ d-c := by
  constructor
  · intro h e
    have bad := h (show pairSum a b c d ad = pairSum a b c d bc by simp [pairSum];omega)
    contradiction
  · intro h i j e
    cases i <;> cases j <;> first | rfl | (simp [pairSum] at e; omega)

theorem zero_test (a b c d : ℤ) (ab' : a<b) (bc' : b<c) (cd' : c<d)
    (tot : a+b+c+d = 0) :
    Function.Injective (pairSum a b c d) ↔ ∀ x, pairSum a b c d x ≠ 0 := by
  rw [regular_square a b c d ab' bc' cd']
  constructor
  · intro h x
    cases x <;> simp [pairSum] <;> omega
  · intro h
    have z := h ad
    simp [pairSum] at z
    omega

theorem zero_partition (a b c d : ℤ) (ab' : a<b) (bc' : b<c) (cd' : c<d)
    (tot : a+b+c+d = 0) (bad : ¬ Function.Injective (pairSum a b c d)) :
    a = -d ∧ b = -c ∧ 0 < c ∧ c < d ∧
      ∀ x, pairSum a b c d x = 0 ↔ x = ad ∨ x = bc := by
  rw [regular_square a b c d ab' bc' cd'] at bad
  refine ⟨by omega,by omega,by omega,cd',?_⟩
  intro x
  cases x <;> simp [pairSum] <;> omega

end QV.Exterior
