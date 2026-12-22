import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-! From finite tuple tests to all parameters over an open orbit label.
The group can carry its Zariski topology, with no separation assumption. -/
namespace QV.Enhancement
open Set
variable {G Γ B Y X : Type*} [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace X]

theorem common_conjugator (C : Γ → Set G) (hc : ∀ w, IsClosed (C w))
    (h : ∀ F : Finset Γ, ∃ g, ∀ w ∈ F, g ∈ C w) :
    ∃ g, ∀ w, g ∈ C w := by
  have ht : ∀ F : Finset Γ, ((Set.univ : Set G) ∩ ⋂ w ∈ F, C w).Nonempty := by
    intro F
    obtain ⟨g, hg⟩ := h F
    exact ⟨g, mem_univ _, mem_iInter₂.mpr hg⟩
  obtain ⟨g, _, hg⟩ := isCompact_univ.inter_iInter_nonempty C hc ht
  exact ⟨g, mem_iInter.mp hg⟩

def satisfies (C : B → Γ → Set G) (F : Finset Γ) : Set B :=
  {b | ∃ g, ∀ w ∈ F, g ∈ C b w}

theorem closed_tuple_locus (C : B → Γ → Set G)
    (hc : ∀ b w, IsClosed (C b w)) (h : ∀ F, IsClosed (satisfies C F)) :
    IsClosed {b | ∃ g, ∀ w, g ∈ C b w} := by
  have e : {b | ∃ g, ∀ w, g ∈ C b w} = ⋂ F : Finset Γ, satisfies C F := by
    ext b
    rw [mem_iInter]
    exact ⟨fun ⟨g, hg⟩ F => ⟨g, fun w _ => hg w⟩, common_conjugator _ (hc b)⟩
  rw [e]
  exact isClosed_iInter h

/-- The choice of lift may depend on the point. Only the projection of
the closed tuple locus is required to be closed on the joint spectrum. -/
theorem extend_dense (C : B → Γ → Set G) (hc : ∀ b w, IsClosed (C b w))
    (h : ∀ F, IsClosed (satisfies C F)) (p : B → Y) (hp : IsClosedMap p)
    (s : X → Y) (hs : Continuous s) {D O : Set X} (hd : Dense D) (ho : IsOpen O)
    (lift : ∀ x ∈ D ∩ O, ∃ b, p b = s x ∧ ∃ g, ∀ w, g ∈ C b w) :
    ∀ x ∈ O, ∃ b, p b = s x ∧ ∃ g, ∀ w, g ∈ C b w := by
  let U := {b | ∃ g, ∀ w, g ∈ C b w}
  have hclosed : IsClosed (s ⁻¹' (p '' U)) :=
    (hp U (closed_tuple_locus C hc h)).preimage hs
  have hsub : D ∩ O ⊆ s ⁻¹' (p '' U) := by
    intro x hx
    obtain ⟨b, hb, hg⟩ := lift x hx
    exact ⟨b, hg, hb⟩
  intro x hx
  have hx' : x ∈ closure (D ∩ O) := ho.closure_inter ⟨hd x, hx⟩
  obtain ⟨b, hg, hb⟩ := closure_minimal hsub hclosed hx'
  exact ⟨b, hb, hg⟩

end QV.Enhancement
