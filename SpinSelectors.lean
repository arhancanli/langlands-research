import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multiplicity form of the odd-class tests for the spin four and six. -/
namespace QV.Spin
variable {a b c e v : ℤ}

/-- The two characters in the exterior square have signs e, v.
The central character sign is c and its cube is e*v^5. -/
theorem exterior_sign (hc : c=e^2) (he : e=1 ∨ e= -1)
    (hv : v=1 ∨ v= -1) (hd : c^3=e*v^5) :
    c=1 ∧ e=v := by
  subst c
  rcases he with rfl|rfl <;> rcases hv with rfl|rfl <;> revert hd <;> decide

/-- a counts copies of i at a transposition. -/
theorem transposition (ha : 0 ≤ a ∧ a ≤ 4)
    (hc : a*(4-a)=4 ∨ a*(4-a)=2) : a=2 ∧ a*(4-a)=4 := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide

/-- Counts of zeta8 and inverse among the two pairs. -/
theorem four_at_four (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (hp : (a+b)%2=0) (hc : a*b+(2-a)*(2-b)=2) : a=1 ∧ b=1 := by
  have h : (a-1)*(b-1)=0 := by linarith
  rcases mul_eq_zero.mp h with h|h <;> omega

/-- a counts i and b,c are binary indicators of zeta12 and inverse. -/
theorem four_at_six (ha : 0 ≤ a ∧ a ≤ 2)
    (h : a*(2-a)+(if b=c then 1 else 0)=2) : a=1 ∧ b=c := by
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
    split at h <;> omega

theorem six_at_two (h : 2*a-6=0) : a=3 ∧ (6-a)%2=1 := by omega

/-- Counts of zeta12, inverse and i in three pairs, from zero
real and imaginary parts of the trace and zero trace of the cube. -/
theorem six_at_six (hr : a+b-2=0) (hi : a-b+2*(c-1)=0)
    (h3 : a-b-(c-1)=0) : a=1 ∧ b=1 ∧ c=1 := by omega

def signs (a : ℤ) := a= -3 ∨ a= -1 ∨ a=1 ∨ a=3

theorem six_cost (ha : signs a) (hb : signs b) :
    0 ≤ a^2 + b^2 - 2 ∧
    (a^2 + b^2 - 2 = 0 ↔ (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1)) := by
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> decide

theorem six_at_four (ha : signs a) (hb : signs b) (hp : (6-a-b)%4=0)
    (hz : a^2+b^2-2=0) : (a=1 ∧ b=1) ∨ (a= -1 ∧ b= -1) := by
  have := (six_cost ha hb).2.mp hz
  omega

/-- The cost vanishes on the wrong determinant with opposite imbalance. -/
theorem determinant_needed : signs 1 ∧ signs (-1) ∧
    (1:ℤ)^2+(-1)^2-2=0 ∧ (6-(1:ℤ)-(-1))%4≠0 := by
  unfold signs
  decide

end QV.Spin
