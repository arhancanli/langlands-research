import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Polygon

/-- All valuations here have been divided by the residue degree. -/
def inducingValue (n d x : ℚ) := x - d*(n-1)/2

def modulusValue (n a d : ℚ) := -d*(n-d-2*a)/2

def coinvariantValue (n a d h : ℚ) := d*(n-a-(d+1)/2) - h

theorem central_balance (n a d x h : ℚ) :
    inducingValue n d x + modulusValue n a d + coinvariantValue n a d h = x - h := by
  unfold inducingValue modulusValue coinvariantValue
  ring

theorem unitary_vertex (n a d h : ℚ) :
    inducingValue n d h + modulusValue n a d + coinvariantValue n a d h = 0 := by
  rw [central_balance, sub_self]

def maxWeight (d H : ℚ) := d*(d-1)/2 - H

def testValue (n d x H : ℚ) :=
  maxWeight d H + d*(n-d) + modulusValue n 0 d + inducingValue n d x

/-- Positive coset count, half modulus, and the largest algebraic
weight give the lower polygon gap, with no shift left over. -/
theorem test_exact (n d x H : ℚ) : testValue n d x H = x - H := by
  unfold testValue maxWeight modulusValue inducingValue
  ring

theorem test_nonnegative (n d x H : ℚ) : 0 ≤ testValue n d x H ↔ H ≤ x := by
  rw [test_exact, sub_nonneg]

theorem central_equality (n x H : ℚ) (pos : 0 ≤ testValue n n x H)
    (neg : 0 ≤ -testValue n n x H) : x = H := by
  rw [test_exact] at pos neg
  exact le_antisymm (sub_nonpos.mp (neg_nonneg.mp neg)) (sub_nonneg.mp pos)

theorem twist_linear (c e d b x : ℚ) (hd : d ≠ 0) :
    c * (x - b) / d + e = (e - (c/d)*b) + (c/d)*x := by
  field_simp
  ring

end QV.Polygon
