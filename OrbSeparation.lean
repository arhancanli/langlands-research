import OrbSubnormal
import Mathlib.GroupTheory.GroupAction.Basic

noncomputable section
namespace QV.OrbitClass

open MulAction

variable {G X I W : Type*} [Group G] [MulAction G X]

/-- The entries of each list and those of distinct lists in the orbit are disjoint. -/
def Separated (w : X → I → W) (x : X) : Prop :=
  ∀ (a b : G) (i j : I), w (a • x) i = w (b • x) j → a • x = b • x ∧ i = j

/-- A simple spectrum over the intermediate field. The source contains one
copy per coset modulo D. -/
def Simple (w : X → I → W) (x : X) (D K : Subgroup G) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ i j, w (a • x) i = w (b • x) j → a⁻¹ * b ∈ D ∧ i = j

theorem same_translate {x : X} {a b : G} :
    a • x = b • x ↔ a⁻¹ * b ∈ stabilizer G x := by
  rw [mem_stabilizer_iff,mul_smul]
  constructor
  · intro e
    rw [← e, inv_smul_smul]
  · intro e
    exact (congrArg (a • ·) e.symm).trans (smul_inv_smul a _)

theorem simple_of_cut {w : X → I → W} {x : X} (hs : Separated (G := G) w x)
    {K D : Subgroup G} (hc : K ⊓ stabilizer G x = D) : Simple w x D K := by
  intro a ha b hb i j e
  obtain ⟨g,r⟩ := hs a b i j e
  rw [← hc]
  exact ⟨⟨K.mul_mem (K.inv_mem ha) hb, same_translate.mp g⟩, r⟩

theorem cut_of_simple [Nonempty I] {w : X → I → W} {x : X}
    {K D : Subgroup G} (hd : D ≤ K ⊓ stabilizer G x) (h : Simple w x D K) :
    K ⊓ stabilizer G x = D := by
  refine le_antisymm ?_ hd
  rintro b ⟨hb,hs⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have e : w ((1 : G) • x) i = w (b • x) i := by
    rw [one_smul,(mem_stabilizer_iff.mp hs)]
  simpa using (h 1 K.one_mem b hb i i e).1

theorem simple_iff_cut [Nonempty I] {w : X → I → W} {x : X}
    (hs : Separated (G := G) w x) {K D : Subgroup G}
    (hd : D ≤ K ⊓ stabilizer G x) :
    Simple w x D K ↔ K ⊓ stabilizer G x = D :=
  ⟨cut_of_simple hd, simple_of_cut hs⟩

theorem intermediate_simple {w : X → I → W} {x : X} (hs : Separated (G := G) w x)
    {D U : Subgroup G} (hc : Cuts (stabilizer G x))
    (hd : D ≤ U ⊓ stabilizer G x) :
    ∃ K : Subgroup G, K ≤ U ∧ D ≤ K ∧ (K.subgroupOf U).IsSubnormal ∧ Simple w x D K := by
  obtain ⟨K,hU,hn,hD⟩ := cuts_in_subgroup hc hd
  exact ⟨K,hU, hD ▸ inf_le_left, hn, simple_of_cut hs hD⟩

theorem not_simple_larger [Nonempty I] {w : X → I → W} {x : X}
    {D U : Subgroup G} (hd : D < U ⊓ stabilizer G x) : ¬ Simple w x D U :=
  fun h => hd.ne (cut_of_simple hd.le h).symm

theorem repeated_but_intermediate [Nonempty I] {w : X → I → W} {x : X}
    (hs : Separated (G := G) w x) {D U : Subgroup G} (hc : Cuts (stabilizer G x))
    (hd : D < U ⊓ stabilizer G x) :
    ¬ Simple w x D U ∧
    ∃ K : Subgroup G, K ≤ U ∧ D ≤ K ∧ (K.subgroupOf U).IsSubnormal ∧ Simple w x D K :=
  ⟨not_simple_larger hd, intermediate_simple hs hc hd.le⟩

end QV.OrbitClass
