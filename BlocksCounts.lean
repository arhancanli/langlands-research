import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A sharp lower bound from the first moment of the available characters.
The order of the binomial moment can grow without any fixed cutoff. -/
namespace QV.Blocks
open Finset

theorem transfer (a b t : ℕ) (h : a ≤ b) :
    (a+1).choose t + b.choose t ≤ a.choose t + (b+1).choose t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.choose_succ_succ' a t, Nat.choose_succ_succ' b t]
    have := Nat.choose_le_choose t h
    omega

theorem tangent (c t d : ℕ) :
    c.choose (t+1) + d*c.choose t ≤ d.choose (t+1) + c*c.choose t := by
  rcases le_total c d with h|h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have := Nat.choose_le_choose t hi
      rw [Nat.choose_succ_succ' i t, Nat.succ_mul]
      omega
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have := Nat.choose_le_choose t hi.le
      rw [Nat.choose_succ_succ' i t, Nat.succ_mul] at ih
      omega

theorem sharp_lower {I : Type*} (s : Finset I) (d : I → ℕ) (c r t : ℕ)
    (h : ∑ i ∈ s, d i = c * s.card + r) (hr : r ≤ s.card) :
    (s.card - r) * c.choose (t+1) + r * (c+1).choose (t+1) ≤
    ∑ i ∈ s, (d i).choose (t+1) := by
  have e := sum_le_sum (s := s) (fun i _ => tangent c t (d i))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, h, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at e
  have eq : (s.card - r) * c.choose (t+1) + r * (c+1).choose (t+1) +
      s.card * (c*c.choose t) =
      s.card * c.choose (t+1) + (c * s.card + r) * c.choose t := by
    rw [Nat.choose_succ_succ' c t]
    conv => rhs; lhs; lhs; rw [← Nat.sub_add_cancel hr]
    conv => rhs; rhs; lhs; lhs; rhs; rw [← Nat.sub_add_cancel hr]
    conv => lhs; rhs; lhs; rw [← Nat.sub_add_cancel hr]
    ring
  exact Nat.le_of_add_le_add_right (eq.le.trans e)

theorem single_count {I : Type*} (s : Finset I) (d : I → ℕ) :
    ∑ i ∈ s, (d i).choose 1 = ∑ i ∈ s, d i := by simp

end QV.Blocks
