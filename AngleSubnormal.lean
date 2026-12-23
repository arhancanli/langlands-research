import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Nilpotent

noncomputable section
namespace QV.Angle

open Subgroup

variable {H : Type*} [Group H] [Finite H]

theorem climb (h : NormalizerCondition H) (n : ℕ) (C : Subgroup H)
    (size : Nat.card H ≤ Nat.card C + n) : C.IsSubnormal := by
  by_cases ht : C = ⊤
  · exact ht.symm ▸ IsSubnormal.top
  have hC := h C (lt_top_iff_ne_top.mpr ht)
  have hlt := card_lt_of_lt hC
  have hle := card_le_of_le (show normalizer (C : Set H) ≤ ⊤ from le_top)
  rw [card_top] at hle
  cases n with
  | zero => omega
  | succ n =>
    refine IsSubnormal.step _ _ hC.le (climb h n _ (by omega)) ?_
    exact normal_subgroupOf_of_le_normalizer le_rfl

theorem nilpotent_subnormal [Group.IsNilpotent H] (C : Subgroup H) :
    C.IsSubnormal :=
  climb Group.normalizerCondition_of_isNilpotent (Nat.card H) C (by omega)

theorem cyclic_preimage {G : Type*} [Group G] [Group.IsNilpotent H]
    (f : G →* H) (h : H) : ((zpowers h).comap f).IsSubnormal :=
  (nilpotent_subnormal (zpowers h)).comap f

end QV.Angle
