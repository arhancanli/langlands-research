import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

noncomputable section
namespace QV.Rim

/-! Stripping off two tangential actions. The abstract input is the
normal subgroup property for a product of two quasisimple groups.
The source group may be infinite. -/

open Function

variable {Γ H K S : Type*} [Group Γ] [Group H] [Group K] [Group S]

/-- No proper normal image can have an index below m. The formulation
uses separation of cosets, avoiding a finiteness assumption on Γ. -/
def NoSmallIndex (S : Type*) [Group S] (m : ℕ) : Prop :=
  ∀ N : Subgroup S, N.Normal → N ≠ ⊤ →
    ∃ t : Fin m → S, ∀ i j, (t i)⁻¹ * t j ∈ N → i = j

theorem normal_projected (a : Γ →* S) (ha : Surjective a) (b : Γ →* H) :
    (b.ker.map a).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  obtain ⟨z,rfl⟩ := ha y
  exact ⟨z * x * z⁻¹, by
    have : b x = 1 := hx
    simp [MonoidHom.mem_ker, this], by simp⟩

theorem kill_one [Fintype H] {m : ℕ} (rigid : NoSmallIndex S m)
    (a : Γ →* S) (ha : Surjective a) (b : Γ →* H)
    (size : Fintype.card H < m) :
    ∀ x, ∃ g, b g = 1 ∧ a g = x := by
  intro x
  change x ∈ b.ker.map a
  suffices h : b.ker.map a = ⊤ by rw [h]; trivial
  by_contra h
  obtain ⟨t, ht⟩ := rigid _ (normal_projected a ha b) h
  choose g hg using fun i => ha (t i)
  have inj : Injective (fun i => b (g i)) := by
    intro i j eq
    apply ht
    exact ⟨(g i)⁻¹ * g j, by
      change b (g i) = b (g j) at eq
      simp [MonoidHom.mem_ker, eq], by simp [hg]⟩
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at le
  exact size.not_ge le

theorem kill_two [Fintype H] [Fintype K] {m : ℕ} (rigid : NoSmallIndex S m)
    (a : Γ →* S) (ha : Surjective a) (b : Γ →* H) (c : Γ →* K)
    (sm : Fintype.card H < m) (sn : Fintype.card K < m) :
    ∀ x, ∃ g, b g = 1 ∧ c g = 1 ∧ a g = x := by
  have h : Surjective (a.comp b.ker.subtype) := by
    intro x
    obtain ⟨g,hb,hg⟩ := kill_one rigid a ha b sm x
    exact ⟨⟨g,hb⟩,hg⟩
  intro x
  obtain ⟨g,hc,hg⟩ :=
    kill_one rigid _ h (c.comp b.ker.subtype) sn x
  exact ⟨g.val, g.property, hc, hg⟩

theorem transitive_on_branches [Fintype H] [Fintype K] {m : ℕ}
    (rigid : NoSmallIndex S m)
    (a : Γ →* S) (ha : Surjective a) (b : Γ →* H) (c : Γ →* K)
    (sm : Fintype.card H < m) (sn : Fintype.card K < m)
    {X : Type*} (branch : S → X) (cover : Surjective branch)
    (act : Γ → X → X)
    (rule : ∀ g, b g = 1 → c g = 1 → ∀ s, act g (branch s) = branch (a g * s)) :
    ∀ x y, ∃ g, act g x = y := by
  intro x y
  obtain ⟨s,rfl⟩ := cover x
  obtain ⟨t,rfl⟩ := cover y
  obtain ⟨g,hb,hc,hg⟩ := kill_two rigid a ha b c sm sn (t * s⁻¹)
  exact ⟨g, by rw [rule g hb hc, hg]; simp⟩

end QV.Rim
