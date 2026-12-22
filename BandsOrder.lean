import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

noncomputable section
namespace QV.Bands

/-! Signed coefficients in Brauer induction and the irreducibility
obstruction at the central Rankin pole. All ranks are allowed here. -/

open Finset
variable {I : Type*} [Fintype I] (a : I → ℤ) (trivial : I → Prop)
  [DecidablePred trivial]

def wt (i : I) : ℤ := if trivial i then 1 else 0

def poles (r : ℕ) (i : I) : ℤ := if trivial i then r else 0

theorem sum_poles (r : ℕ) :
    ∑ i, a i * poles trivial r i = (∑ i, a i * wt trivial i) * (r : ℤ) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : trivial i <;> simp [h, wt, poles]

theorem exact_multiplicity (h : ∑ i, a i * wt trivial i = 1)
    (r : ℕ) (b : I → ℤ) (loc : ∀ i, b i = poles trivial r i) :
    ∑ i, a i * b i = (r : ℤ) := by
  rw [funext loc, sum_poles, h, one_mul]

theorem single (h : ∑ i, a i * wt trivial i = 1)
    (r : ℕ) (b : I → ℤ) (loc : ∀ i, b i = poles trivial r i)
    (cusp : ∑ i, a i * b i = 1) : r = 1 := by
  rw [exact_multiplicity a trivial h r b loc] at cusp
  omega

theorem exclude_pair (h : ∑ i, a i * wt trivial i = 1)
    (b : I → ℤ) (loc : ∀ i, b i = poles trivial 2 i)
    (cusp : ∑ i, a i * b i = 1) : False := by
  have := single a trivial h 2 b loc cusp
  omega

-- A determinant exponent on a centered pair cannot be a
-- nonzero integer when its absolute value is strictly below one.
theorem centered (x : ℤ) (lo : -1 < x) (hi : x < 1) : x = 0 := by omega

theorem complement (a b : ℤ) (h : a+b=0) : b = -a := by omega

end QV.Bands
