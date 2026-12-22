import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace QV.Orbit

/-! A braid-fan ray is a nonconstant binary function on a cycle.
The edges which decrease give a nonempty proper set of characters.
On a proper subset the differences of successive coordinate vectors
are independent. -/
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] (f : Equiv.Perm I)

def oneCycle (f : Equiv.Perm I) : Prop :=
  ∀ S : Set I, (∀ i, i ∈ S → f i ∈ S) → ∀ i ∈ S, ∀ j, j ∈ S

def drops (f : Equiv.Perm I) (B : Set I) [DecidablePred (· ∈ B)] : Finset I :=
  univ.filter fun i => i ∈ B ∧ f i ∉ B

omit [DecidableEq I] in
theorem crosses (cyc : oneCycle f) (B : Set I) [DecidablePred (· ∈ B)]
    (i j : I) (hi : i ∈ B) (hj : j ∉ B) : (drops f B).Nonempty := by
  by_contra h
  apply hj
  apply cyc B _ i hi j
  intro k hk
  by_contra he
  exact h ⟨k,by simp [drops,hk,he]⟩

omit [DecidableEq I] in
theorem nontrivial (cyc : oneCycle f) (B : Set I) [DecidablePred (· ∈ B)]
    (i j : I) (hi : i ∈ B) (hj : j ∉ B)
    (a : I → ℕ) (d : ℕ) (pos : ∀ k, 0 < a k) (sumlt : ∑ k, a k < d) :
    0 < ∑ k ∈ drops f B, a k ∧ ∑ k ∈ drops f B, a k < d := by
  constructor
  · exact sum_pos (fun k _ => pos k) (crosses f cyc B i j hi hj)
  · exact lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ _)) sumlt

omit [Fintype I] [DecidableEq I] in
theorem independent (cyc : oneCycle f) {R : Type*} (a : I → R)
    (balance : ∀ j, a j = a (f.symm j)) (i : I) :
    ∀ j, a j = a i := by
  let S : Set I := {j | a j = a i}
  have h : ∀ k, k ∈ S → f k ∈ S := by
    intro k hk
    change a (f k) = a i
    rw [balance (f k), f.symm_apply_apply]
    exact hk
  exact cyc S h i rfl

theorem boundary_relations (cyc : oneCycle f) (a : I → ℤ)
    (edge : ∀ k, ∑ i, a i * ((if i = k then 1 else 0) -
      (if f i = k then 1 else 0)) = 0) (i : I) (miss : a i = 0) :
    ∀ j, a j = 0 := by
  have h : ∀ j, a j = a (f.symm j) := by
    intro j
    have hj := edge j
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← Equiv.eq_symm_apply] at hj
    simpa [sub_eq_zero] using hj
  exact fun j => (independent f cyc a h i j).trans miss

end QV.Orbit
