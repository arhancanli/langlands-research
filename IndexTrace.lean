import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

noncomputable section
namespace QV.Index

/- Passing from a moving correspondence to a fixed one and then
restricting to the supported summand. All maps can be read in a
category of complexes. The comparison on the total direct image
suffices. -/
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

theorem fixed_summand {M F A B : C}
    (compare : M ⟶ F) [Epi compare] (proj : F ⟶ A) (inc : A ⟶ F)
    (s : M ⟶ B) (t : B ⟶ A)
    (comm : compare ≫ proj = s ≫ t) (part : inc ≫ proj = 𝟙 A)
    (vanish : 𝟙 B = 0) : 𝟙 A = 0 := by
  have h : proj = 0 := by
    apply (cancel_epi compare).mp
    rw [comm,comp_zero, ← Category.id_comp t, vanish, zero_comp, comp_zero]
  rw [← part,h,comp_zero]

theorem local_composite {D P A E : C}
    (cup : D ⟶ P) (atSection : P ⟶ A) (cap : A ⟶ E)
    (vanish : 𝟙 P = 0) : (cup ≫ atSection) ≫ cap = 0 := by
  rw [← Category.id_comp atSection,vanish,zero_comp,comp_zero,zero_comp]

theorem retained_class {D W P A E : C}
    (cup : D ⟶ P) (atSection : P ⟶ A)
    (model : D ⟶ W) (basechange : W ⟶ A)
    (cap : A ⟶ E) (original : W ⟶ E)
    (naturality : cup ≫ atSection = model ≫ basechange)
    (restrict : basechange ≫ cap = original) (vanish : 𝟙 P = 0) :
    model ≫ original = 0 := by
  rw [← restrict,← Category.assoc,← naturality]
  exact local_composite cup atSection cap vanish

theorem retract_nonzero {X Y Z : C} (i : Y ⟶ Z) (r : Z ⟶ Y)
    (split : i ≫ r = 𝟙 Y) (a : X ⟶ Y) (ha : a ≠ 0) : a ≫ i ≠ 0 := by
  intro h
  apply ha
  rw [← Category.comp_id a,← split,← Category.assoc,h,zero_comp]

end QV.Index
