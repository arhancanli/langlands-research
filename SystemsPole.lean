import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

noncomputable section
namespace QV.Systems

open Finset

variable {G I K : Type} [Group G] [Fintype G] [Field K]

/-- The argument of the sum is a character on a subgroup, extended by zero.
The factor 1 / |H| may be absorbed in the argument. -/
def conjugateSum (f : G → K) (g : G) : K := ∑ x : G, f (x*g*x⁻¹)

theorem sum_conjugate (f : G → K) (x : G) :
    (∑ g : G, f (x*g*x⁻¹)) = ∑ g : G, f g :=
  Equiv.sum_comp (MulAut.conj x).toEquiv f

theorem total_conjugateSum (f : G → K) :
    ∑ g : G, conjugateSum f g = (Fintype.card G : K) * ∑ g, f g := by
  unfold conjugateSum
  rw [sum_comm]
  simp_rw [sum_conjugate]
  simp

variable [Fintype I]

theorem brauer_average (a : I → K) (f : I → G → K) (χ : G → K)
    (h : ∀ g, χ g = ∑ i, a i * conjugateSum (f i) g) :
    (∑ g, χ g) = (Fintype.card G : K) * ∑ i, a i * ∑ g, f i g := by
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, total_conjugateSum, mul_left_comm]

variable [CharZero K]

theorem brauer_one (a : I → K) (f : I → G → K)
    (h : ∀ g, (1 : K) = ∑ i, a i * conjugateSum (f i) g) :
    (∑ i, a i * ∑ g, f i g) = 1 := by
  have e := brauer_average a f (fun _ => 1) h
  have c : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (by exact Fintype.card_ne_zero)
  apply mul_left_cancel₀ c
  rw [← e]
  simp

/-- When all the diagonal Rankin--Selberg factors contribute and
no off-diagonal pair contributes, the signed order is the block count. -/
theorem block_count (a : I → K) (f : I → G → K)
    (h : ∀ g, (1 : K) = ∑ i, a i * conjugateSum (f i) g)
    (m : ℕ) (orders : I → K) (ho : ∀ i, orders i = (m : K) * ∑ g, f i g) :
    (∑ i, a i * orders i) = (m : K) := by
  simp_rw [ho, mul_left_comm (a _) (m : K)]
  rw [← mul_sum, brauer_one a f h, mul_one]

theorem simple_pole (a : I → K) (f : I → G → K)
    (h : ∀ g, (1 : K) = ∑ i, a i * conjugateSum (f i) g)
    (m : ℕ) (orders : I → K) (ho : ∀ i, orders i = (m : K) * ∑ g, f i g)
    (hone : (∑ i, a i * orders i) = 1) : m = 1 := by
  rw [block_count a f h m orders ho] at hone
  exact Nat.cast_eq_one.mp hone

end QV.Systems
