import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
namespace QV.Retained

/-! Descent of a comparison on the Hecke test category.
We work with ordinary categories, i.e. on homotopy categories after
the functorial comparisons have been constructed. -/
open CategoryTheory
universe u v w a b c
variable {C : Type u} [Category.{a} C] {D : Type v} [Category.{b} D]
  {E : Type w} [Category.{c} E]

/-- Every comparison between pulled back test functors comes from
a comparison downstairs. Only fullness is needed here. -/
def Descends (L : C ⥤ D) (F G : D ⥤ E) : Prop :=
  ∀ α : L ⋙ F ⟶ L ⋙ G, ∃ β : F ⟶ G, ∀ x, α.app x = β.app (L.obj x)

theorem comparison_square (L : C ⥤ D) (F G : D ⥤ E)
    (desc : Descends L F G) (α : L ⋙ F ⟶ L ⋙ G)
    {x y : C} (e : L.obj x ≅ L.obj y) :
    α.app x = F.map e.hom ≫ α.app y ≫ G.map e.inv := by
  obtain ⟨β,hβ⟩ := desc α
  rw [hβ x, hβ y, ← Category.assoc, β.naturality, Category.assoc,
    ← G.map_comp, e.hom_inv_id, G.map_id, Category.comp_id]

theorem test_after_projector (L : C ⥤ D) (F G : D ⥤ E)
    (desc : Descends L F G) (P : C ⥤ C) (e : P ⋙ L ≅ L)
    (α : L ⋙ F ⟶ L ⋙ G) (h : ∀ x, IsIso (α.app (P.obj x))) (x : C) :
    IsIso (α.app x) := by
  rw [comparison_square L F G desc α (x := x) (y := P.obj x) (e.app x).symm]
  have := h x
  infer_instance

theorem equality_after_projector (L : C ⥤ D) (F G : D ⥤ E)
    (desc : Descends L F G) (P : C ⥤ C) (e : P ⋙ L ≅ L)
    (α β : L ⋙ F ⟶ L ⋙ G) (h : ∀ x, α.app (P.obj x) = β.app (P.obj x)) :
    α = β := by
  apply NatTrans.ext
  funext x
  rw [comparison_square L F G desc α (x := x) (y := P.obj x) (e.app x).symm,
      comparison_square L F G desc β (x := x) (y := P.obj x) (e.app x).symm, h]

/-- Projection of the counit after applying a coreflection.
One triangle identity and invertibility of the unit suffice. -/
theorem projected_counit {j : C ⥤ D} {p : D ⥤ C} (adj : j ⊣ p)
    (x : D) [IsIso (adj.unit.app (p.obj x))] :
    IsIso (j.map (p.map (adj.counit.app x))) := by
  have h : p.map (adj.counit.app x) = inv (adj.unit.app (p.obj x)) := by
    rw [← cancel_epi (adj.unit.app (p.obj x)), adj.right_triangle_components,
      IsIso.hom_inv_id]
    rfl
  rw [h]
  infer_instance

end QV.Retained
