import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Basic

/-! Coset grouping for a localized chamber relation.
We use inverses of representatives of G / H as representatives of H \ G. -/

namespace QV.Discrete

variable {G : Type*} [Group G] (H : Subgroup G)

noncomputable def rep (q : G ⧸ H) : G := q.out⁻¹

noncomputable def combine (x : H × (G ⧸ H)) : G := x.1.1 * rep H x.2

theorem recover (h : H) (q : G ⧸ H) :
    ((combine H (h,q))⁻¹ : G) = q.out * h.val⁻¹ := by
  simp [combine,rep]

theorem class_recover (h : H) (q : G ⧸ H) :
    (↑((combine H (h,q))⁻¹) : G ⧸ H) = q := by
  rw [recover,QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property),
    QuotientGroup.out_eq']

theorem combine_injective : Function.Injective (combine H) := by
  rintro ⟨h,q⟩ ⟨h',q'⟩ he
  have hq : q = q' := (class_recover H h q).symm.trans
    ((congrArg (fun g : G => (↑(g⁻¹) : G ⧸ H)) he).trans (class_recover H h' q'))
  subst q'
  have hh : h.val = h'.val := mul_right_cancel (b := rep H q) he
  rw [Subtype.ext hh]

variable [Fintype G] [Fintype H] [Fintype (G ⧸ H)]

theorem combine_bijective : Function.Bijective (combine H) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨combine_injective H, ?_⟩
  rw [Fintype.card_prod, mul_comm, ← Fintype.card_prod]
  exact (Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H))).symm

theorem coset_sum {R : Type*} [AddCommMonoid R] (f : G → R) :
    ∑ h : H, ∑ q : G ⧸ H, f (h.val * rep H q) = ∑ g, f g := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_bijective (combine H) (combine_bijective H) _ _ (fun _ => rfl)

end QV.Discrete
