import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card

noncomputable section
namespace QV.Carve

/-! Two opposite weights of a root string must lie in the same
block. We evaluate the weights on determinant-one cocharacters. -/
open Finset
variable {I J D : Type*} [DecidableEq I] [DecidableEq J] [Fintype I]
  (f : I → J) (W : I → D → ℤ)

def block (f : I → J) (x : I) := univ.filter fun y => f y = f x

def PairTest (f : I → J) (W : I → D → ℤ) : Prop :=
  ∀ i j, f i = f j → i ≠ j →
    ∃ z, ∀ a, W a z = (if a = i then 1 else 0) - (if a = j then 1 else 0)

def shortSum (f : I → J) (W : I → D → ℤ) (x : I) (z : D) : ℤ :=
  if (block f x).card = 1 then 2 * W x z else ∑ a ∈ block f x, W a z

omit [DecidableEq I] in
theorem block_self (x : I) : x ∈ block f x := by simp [block]

omit [DecidableEq I] in
theorem block_char (x y : I) : y ∈ block f x ↔ f y = f x := by simp [block]

theorem pair_fills (h : PairTest f W) {a a' b b' : I}
    (ha : f a' = f a) (hb : f b' = f b) (hne : f a ≠ f b)
    (eq : ∀ z, W a z + W a' z = W b z + W b' z) :
    block f a = {a, a'} := by
  ext i
  rw [block_char, mem_insert, mem_singleton]
  refine ⟨fun hi => ?_, by rintro (rfl|rfl) <;> simp_all⟩
  by_contra hn
  have ia : i ≠ a := fun c => hn (Or.inl c)
  have ia' : i ≠ a' := fun c => hn (Or.inr c)
  have ba : b ≠ a := fun c => hne (congrArg f c.symm)
  have bi : b ≠ i := fun c => hne (hi.symm.trans (congrArg f c.symm))
  have ba' : b' ≠ a := fun c => hne ((congrArg f c.symm).trans hb)
  have bi' : b' ≠ i := fun c => hne (hi.symm.trans ((congrArg f c.symm).trans hb))
  obtain ⟨z,hz⟩ := h a i hi.symm ia.symm
  have e := eq z
  by_cases aa : a' = a <;>
    simp [hz, ia.symm, ia'.symm, ba, bi, ba', bi', aa] at e

theorem pair_sum {a a' : I} (h : block f a = {a,a'}) (z : D) :
    shortSum f W a z = W a z + W a' z := by
  unfold shortSum
  rw [h]
  by_cases e : a = a'
  · subst a'; simp [two_mul]
  · simp [e]

theorem pair_small {a a' : I} (h : block f a = {a,a'}) :
    (block f a).card ≤ 2 := by
  rw [h]
  by_cases e : a = a'
  · subst a'; simp
  · simp [e]

theorem no_cross (h : PairTest f W)
    (dist : ∀ i j, f i ≠ f j → (block f i).card ≤ 2 → (block f j).card ≤ 2 →
      shortSum f W i ≠ shortSum f W j)
    {a a' b b' : I} (ha : f a' = f a) (hb : f b' = f b)
    (eq : ∀ z, W a z + W a' z = W b z + W b' z) : f a = f b := by
  by_contra hne
  have x := pair_fills f W h ha hb hne eq
  have y := pair_fills f W h hb ha (Ne.symm hne) fun z => (eq z).symm
  apply dist _ _ hne (pair_small f x) (pair_small f y)
  exact funext fun z => by rw [pair_sum f W x, pair_sum f W y, eq z]

end QV.Carve
