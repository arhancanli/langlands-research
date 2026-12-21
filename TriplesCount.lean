import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! Counting unordered middle summands meeting a distinguished family. -/
namespace QV.Triples
open Finset
variable {α β γ : Type*} [DecidableEq α]

def tested (d : ℕ) (s t : Finset α) :=
  s.powersetCard d \ (s \ t).powersetCard d

theorem mem_tested (d : ℕ) (s t u : Finset α) :
    u ∈ tested d s t ↔ u ⊆ s ∧ u.card=d ∧ ∃ i ∈ u, i ∈ t := by
  rw [tested,mem_sdiff,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨h,hc⟩,hn⟩
    refine ⟨h,hc,?_⟩
    by_contra! hh
    exact hn ⟨fun i hi => mem_sdiff.mpr ⟨h hi,hh i hi⟩,hc⟩
  · rintro ⟨h,hc,i,hi,hit⟩
    exact ⟨⟨h,hc⟩,fun hn => (mem_sdiff.mp (hn.1 hi)).2 hit⟩

theorem tested_card (d : ℕ) (s t : Finset α) (ht : t ⊆ s) :
    (tested d s t).card = s.card.choose d - (s.card-t.card).choose d := by
  have hh : (s \ t).powersetCard d ⊆ s.powersetCard d := by
    intro u hu
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨h.trans sdiff_subset,hc⟩
  rw [tested,card_sdiff_of_subset hh,card_powersetCard,card_powersetCard,card_sdiff_of_subset ht]

theorem cusp_lower_bound (d : ℕ) (s t : Finset α) (ht : t ⊆ s) (chars : Finset β)
    (cusps : Finset γ) (f : β × Finset α → γ)
    (hmem : ∀ x ∈ chars ×ˢ tested d s t, f x ∈ cusps)
    (hsep : Set.InjOn f ↑(chars ×ˢ tested d s t)) :
    chars.card * (s.card.choose d - (s.card-t.card).choose d) ≤ cusps.card := by
  classical
  rw [← tested_card d s t ht, ← card_product, ← card_image_of_injOn hsep]
  exact card_le_card (image_subset_iff.mpr hmem)

end QV.Triples
