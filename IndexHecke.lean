import IndexSupport

noncomputable section
namespace QV.Index

/- Combine the two diagram arguments. P is the total cohomology
at the modification with a fixed leg. D is the original test.
The detection input is an implication about a local class, not
an assumption that a sheaf is ULA at the original point. -/
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

theorem one_ended {X Y W A D P M F B : C}
    (compare : M ⟶ F) [Epi compare] (proj : F ⟶ P) (inc : P ⟶ F)
    (s : M ⟶ B) (t : B ⟶ P)
    (leg : compare ≫ proj = s ≫ t) (part : inc ≫ proj = 𝟙 P)
    (motion : 𝟙 B = 0)
    {e : X ⟶ Y} (hw : onSupport e W) (ha : onSupport e A)
    (cup : D ⟶ P) (sectionMap : P ⟶ A) (b : W ⟶ A)
    (model : D ⟶ W) (localClass : W ⟶ X) (cap : A ⟶ Y)
    (comm : b ≫ cap = localClass ≫ e)
    (natural : cup ≫ sectionMap = model ≫ b)
    (detect : 𝟙 D ≠ 0 → model ≫ localClass ≠ 0) : 𝟙 D = 0 := by
  by_contra h
  exact localized_detection hw ha cup sectionMap b model localClass cap comm natural
    (detect h) (fixed_summand compare proj inc s t leg part motion)

theorem conic_factor {D E T : C}
    (unit : D ⟶ T) (enter : T ⟶ E)
    (project : E ⟶ T) (trace : T ⟶ D)
    (cap : (unit ≫ enter) ≫ (project ≫ trace) = 𝟙 D)
    (live : 𝟙 D ≠ 0) : enter ≫ project ≠ 0 := by
  intro h
  rw [Category.assoc,← Category.assoc enter, h,zero_comp,comp_zero] at cap
  exact live cap.symm

end QV.Index
