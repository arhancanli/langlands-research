import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
namespace QV.Polygon

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def orbitSet (A : Submonoid (Module.End R M)) (L : Submodule R M) : Set M :=
  {x | ∃ f ∈ A, ∃ y ∈ L, f y = x}

theorem orbit_contains (A : Submonoid (Module.End R M)) (L : Submodule R M) :
    L ≤ span R (orbitSet A L) := by
  intro x hx
  exact subset_span ⟨1,A.one_mem,x,hx,rfl⟩

theorem orbit_stable (A : Submonoid (Module.End R M)) (L : Submodule R M)
    (f : Module.End R M) (hf : f ∈ A) (x : M) (hx : x ∈ span R (orbitSet A L)) :
    f x ∈ span R (orbitSet A L) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨g,hg,y,hy,rfl⟩ := hx
      exact subset_span ⟨f*g,A.mul_mem hf hg,y,hy,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact smul_mem _ r ha

/-- A uniform denominator for a whole operator monoid gives one
finitely generated stable lattice. Finite generation of the monoid
is not needed. -/
theorem bounded_orbit_lattice [IsNoetherianRing R]
    (A : Submonoid (Module.End R M)) (L B : Submodule R M) (fin : B.FG)
    (h : ∀ f ∈ A, ∀ x ∈ L, f x ∈ B) :
    ∃ L' : Submodule R M, L ≤ L' ∧ L' ≤ B ∧ L'.FG ∧
      ∀ f ∈ A, ∀ x ∈ L', f x ∈ L' := by
  have hb : span R (orbitSet A L) ≤ B := by
    refine span_le.mpr ?_
    rintro x ⟨f,hf,y,hy,rfl⟩
    exact h f hf y hy
  exact ⟨_,orbit_contains A L,hb,fin.of_le hb,orbit_stable A L⟩

end QV.Polygon
