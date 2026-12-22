import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite-dimensional atomic images of a dense space and
the module of vectors locally finite for a single algebra. -/
noncomputable section
open Topology
namespace QV.Projection

section Atom
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F]

theorem frame_embedding {B : F →ₗ[K] E} (hb : Function.Injective B) : IsEmbedding B :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hb)).isEmbedding

theorem atom_surjective (S : Submodule K E) (hS : Dense (S : Set E))
    (p : E →ₗ[K] F) (hp : Continuous p) (hs : Function.Surjective p) (y : F) :
    ∃ x ∈ S, p x = y := by
  obtain ⟨x, rfl⟩ := hs y
  have hc : p x ∈ closure (p '' (S : Set E)) :=
    image_closure_subset_closure_image hp ⟨x, hS x, rfl⟩
  have hcl : IsClosed (p '' (S : Set E)) :=
    (Submodule.map p S).closed_of_finiteDimensional
  rwa [hcl.closure_eq] at hc

theorem atom_in_range (S : Submodule K E) (hS : Dense (S : Set E))
    (p : E →ₗ[K] F) (hp : Continuous p) (i : F →ₗ[K] E)
    (hs : ∀ y, p (i y) = y) (hstab : ∀ x ∈ S, i (p x) ∈ S) (y : F) :
    i y ∈ S := by
  obtain ⟨x, hx, rfl⟩ := atom_surjective S hS p hp (fun z => ⟨i z, hs z⟩) y
  exact hstab x hx

end Atom

section Finite
variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]

/-- Every vector has a finite-dimensional R-orbit. Over a Noetherian
finite module their sum is finite dimensional. -/
theorem finite_of_local (U : Submodule R V) [IsNoetherian R V]
    (h : ∀ x ∈ U, FiniteDimensional K ((Submodule.span R ({x} : Set V)))) :
    FiniteDimensional K U := by
  have hu := IsNoetherian.noetherian U
  obtain ⟨s, hs⟩ := hu
  suffices hfin : ∀ t : Finset V, (t : Set V) ⊆ U →
      FiniteDimensional K (Submodule.span R (t : Set V)) by
    have hh : (s : Set V) ⊆ U := hs ▸ Submodule.subset_span
    subst U
    exact hfin s hh
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    change FiniteDimensional K ((Submodule.span R (↑(∅ : Finset V) : Set V)).restrictScalars K)
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.restrictScalars_bot]
    infer_instance
  | @insert x t _ ih =>
    intro ht
    rw [Finset.coe_insert, Submodule.span_insert]
    have : FiniteDimensional K ((Submodule.span R ({x} : Set V)).restrictScalars K) :=
      h x (ht (Finset.mem_insert_self _ _))
    have : FiniteDimensional K ((Submodule.span R (↑t : Set V)).restrictScalars K) :=
      ih fun _ hy => ht (Finset.mem_insert_of_mem hy)
    change FiniteDimensional K
      (((Submodule.span R ({x} : Set V)) ⊔ (Submodule.span R (↑t : Set V))).restrictScalars K)
    rw [Submodule.restrictScalars_sup]
    infer_instance

end Finite
end QV.Projection
