import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Nilpotent

noncomputable section
namespace QV.OrbitClass

open Subgroup
variable {G P : Type*} [Group G] [Group P]

/-- Every subgroup of a finite nilpotent group lies below a normal chain. -/
theorem nil_chain [Finite P] [Group.IsNilpotent P] (D : Subgroup P) :
    D.IsSubnormal := by
  induction D using WellFoundedGT.induction with
  | ind H ih =>
    by_cases h : H = ⊤
    · rw [h]
      exact .top
    have lt : H < normalizer (H : Set P) := by
      apply lt_of_le_of_ne le_normalizer
      exact fun e => h (normalizerCondition_iff_only_full_group_self_normalizing.mp
        Group.normalizerCondition_of_isNilpotent H e.symm)
    exact .step _ _ lt.le (ih _ lt)
      ((normal_subgroupOf_iff_le_normalizer lt.le).2 le_rfl)

/-- The intersection condition used to lift a monomial presentation. -/
def Cuts (T : Subgroup G) : Prop :=
  ∀ D : Subgroup G, D ≤ T → ∃ K : Subgroup G, K.IsSubnormal ∧ K ⊓ T = D

theorem cuts_nil_quotient [Finite P] [Group.IsNilpotent P]
    (T : Subgroup G) (f : G →* P) (hf : Set.InjOn f (T : Set G)) : Cuts T := by
  intro D hd
  refine ⟨(D.map f).comap f, IsSubnormal.comap f (nil_chain _), ?_⟩
  ext x
  constructor
  · rintro ⟨⟨y, hy, ey⟩, hx⟩
    exact (hf (hd hy) hx ey) ▸ hy
  · exact fun h => ⟨⟨x,h,rfl⟩,hd h⟩

theorem cuts_subnormal [Finite G] (T : Subgroup G) [Group.IsNilpotent T]
    (hs : T.IsSubnormal) : Cuts T := by
  intro D hd
  exact ⟨D, IsSubnormal.trans hd (nil_chain _) hs, inf_eq_left.mpr hd⟩

theorem cuts_in_subgroup {T U D : Subgroup G} (ht : Cuts T) (hd : D ≤ U ⊓ T) :
    ∃ K : Subgroup G, K ≤ U ∧ (K.subgroupOf U).IsSubnormal ∧ K ⊓ T = D := by
  obtain ⟨B,hB,hbt⟩ := ht D (hd.trans inf_le_right)
  refine ⟨U ⊓ B,inf_le_left,?_,?_⟩
  · have e : (U ⊓ B).subgroupOf U = B.subgroupOf U := by
      ext x
      exact and_iff_right x.property
    rw [e]
    exact hB.subgroupOf
  · rw [inf_assoc,hbt,inf_eq_right.mpr (hd.trans inf_le_left)]

theorem cuts_trans {T U : Subgroup G} (hu : U.IsSubnormal)
    (hT : T ≤ U) (hc : Cuts (T.subgroupOf U)) : Cuts T := by
  intro D hd
  obtain ⟨A, ha, e⟩ := hc (D.subgroupOf U) (fun _ hx => hd hx)
  refine ⟨A.map U.subtype,ha.trans' hu,?_⟩
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    have hy' : y ∈ A ⊓ T.subgroupOf U := ⟨hy,h⟩
    rw [e] at hy'
    exact hy'
  · intro h
    let y : U := ⟨x, hT (hd h)⟩
    have hy : y ∈ D.subgroupOf U := h
    rw [← e] at hy
    exact ⟨⟨y,hy.1,rfl⟩,hd h⟩

theorem cuts_of_retract [Finite G] (T : Subgroup G) [Group.IsNilpotent T]
    (r : G →* T) (hr : ∀ x : T, r x = x) : Cuts T := by
  apply cuts_nil_quotient T r
  intro x hx y hy e
  have h : (⟨x, hx⟩ : T) = ⟨y,hy⟩ :=
    (hr ⟨x,hx⟩).symm.trans (e.trans (hr ⟨y,hy⟩))
  exact congrArg Subtype.val h

end QV.OrbitClass
