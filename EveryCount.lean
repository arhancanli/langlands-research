import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace QV.Every

open MulAction

variable {G X : Type*} [Group G]

theorem generator_mem (H : Subgroup G) (x : G) (hx : Subgroup.zpowers x = ⊤) :
    x ∈ H ↔ H = ⊤ := by
  rw [← Subgroup.zpowers_le, hx, top_le_iff]

/-- Coincidence of counts suffices for the generating character. -/
theorem character_test [Finite G] (x : G) (hx : Subgroup.zpowers x = ⊤)
    (stabilizing trivialOn : Subgroup G)
    (h : Nat.card stabilizing = Nat.card trivialOn) :
    x ∈ stabilizing ↔ x ∈ trivialOn := by
  rw [generator_mem stabilizing x hx, generator_mem trivialOn x hx,
    ← stabilizing.card_eq_iff_eq_top, ← trivialOn.card_eq_iff_eq_top, h]

theorem pole_count [Finite G] (x : G) (hx : Subgroup.zpowers x = ⊤)
    (stabilizing trivialOn : Subgroup G) (p : ℕ)
    (hs : p = Nat.card stabilizing) (ht : p = Nat.card trivialOn) :
    x ∈ stabilizing ↔ x ∈ trivialOn :=
  character_test x hx _ _ (hs.symm.trans ht)

theorem full_mean [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (fixedBy X g)]
    [Fintype (Quotient (orbitRel G X))]
    (h : Fintype.card (Quotient (orbitRel G X)) = 1) :
    (∑ g : G, Fintype.card (fixedBy X g)) = Fintype.card G := by
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, h, one_mul]

end QV.Every
