import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace QV.Twists

open Module

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def meet (S : J → Submodule K V) (s : Finset J) := ⨅ i ∈ s, S i

omit [FiniteDimensional K V] in
theorem meet_spec (S : J → Submodule K V) (s : Finset J) (x : V) :
    x ∈ meet S s ↔ ∀ i ∈ s, x ∈ S i := by
  simp only [meet,Submodule.mem_iInf]

theorem finite_intersection (S : J → Submodule K V) :
    ∃ s : Finset J, ∀ x : V, x ∈ meet S s → ∀ i, x ∈ S i := by
  classical
  have he : ∃ n : ℕ, ∃ s : Finset J, finrank K (meet S s)=n :=
    ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec he
  refine ⟨s,?_⟩
  intro x hx i
  have hle : meet S (insert i s) ≤ meet S s := by
    intro y hy
    rw [meet_spec] at hy ⊢
    exact fun j hj => hy j (Finset.mem_insert_of_mem hj)
  have hm : finrank K (meet S s) ≤ finrank K (meet S (insert i s)) := by
    rw [hs]
    exact Nat.find_min' he ⟨_,rfl⟩
  rw [← Submodule.eq_of_le_of_finrank_le hle hm] at hx
  exact (meet_spec _ _ _).mp hx i (Finset.mem_insert_self _ _)

end QV.Twists
