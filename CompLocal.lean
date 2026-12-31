import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

noncomputable section
namespace QV.Companions

variable {P I D C U : Type} [Group P] [Group I] [Group D] [Group C] [Group U]

/-- Ramification data in a local Galois group. The two quotients are
cyclic and the image of a finite p-group contains the wild kernel. -/
theorem decomposition_solvable [IsCyclic C] [IsCyclic U] [Finite P]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p P)
    (w : P →* I) (t : I →* C) (i : I →* D) (u : D →* U)
    (hw : t.ker ≤ w.range) (hi : u.ker ≤ i.range) : Group.IsSolvable D := by
  have hP := hp.isNilpotent
  have hI := Group.isSolvable_of_ker_le_range w t hw
  exact Group.isSolvable_of_ker_le_range i u hi

variable {G A J : Type} [Group G]

/-- Restriction to the local subgroup uses exactly one solvable
preimage. This works for arbitrary functions or operator data. -/
theorem compare_local (φ : G →* D) (ι : I →* G) (f g : G → A)
    (hs : Group.IsSolvable (φ.comp ι).range)
    (h : ∀ H : Subgroup D, Group.IsSolvable H → ∀ x ∈ H.comap φ, f x = g x) :
    f ∘ ι = g ∘ ι := by
  funext x
  exact h (φ.comp ι).range hs (ι x) ⟨x, rfl⟩

theorem one_local_model (φ : G →* D) (ι : I →* G)
    (T : J → G → A) (localData : Subgroup D → G → A)
    (hs : Group.IsSolvable (φ.comp ι).range)
    (h : ∀ H : Subgroup D, Group.IsSolvable H → ∀ j x, x ∈ H.comap φ → T j x = localData H x) :
    ∃ H : Subgroup D, Group.IsSolvable H ∧ ∀ j, T j ∘ ι = localData H ∘ ι := by
  refine ⟨(φ.comp ι).range, hs, ?_⟩
  intro j
  funext x
  exact h (φ.comp ι).range hs j (ι x) ⟨x,rfl⟩

/-- Intersecting a subgroup with the local decomposition group
does not change its local preimage. -/
theorem local_intersection (φ : G →* D) (ι : I →* G) (H : Subgroup D) :
    (H ⊓ (φ.comp ι).range).comap (φ.comp ι) = H.comap (φ.comp ι) := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h,x,rfl⟩⟩

end QV.Companions
