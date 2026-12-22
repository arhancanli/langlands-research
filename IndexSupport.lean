import IndexTrace

noncomputable section
namespace QV.Index

/- A complex carried by a closed subset has the following
lifting property against the counit for cohomology with support.
We only require its uniqueness and existence, so that the argument
works before choosing a model for the derived categories. -/
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C]
variable {X Y T W A D P : C}

def onSupport (e : X ⟶ Y) (T : C) :=
  ∀ f : T ⟶ Y, ∃! g : T ⟶ X, g ≫ e = f

theorem supported_unique {e : X ⟶ Y} (h : onSupport e T)
    (f g : T ⟶ X) (w : f ≫ e = g ≫ e) : f = g := by
  obtain ⟨m,_,hm⟩ := h (g ≫ e)
  exact (hm f w).trans (hm g rfl).symm

theorem supported_natural {e : X ⟶ Y} (h : onSupport e W)
    (b : W ⟶ A) (localClass : W ⟶ X) (localCap : A ⟶ X)
    (cap : A ⟶ Y) (lift : localCap ≫ e = cap)
    (comm : b ≫ cap = localClass ≫ e) : b ≫ localCap = localClass := by
  apply supported_unique h
  rw [Category.assoc,lift,comm]

variable [HasZeroMorphisms C]

/- The restriction map lands in cohomology with support. Its
ordinary composite could vanish even if the supported one survives. -/
theorem localized_index {e : X ⟶ Y} (hw : onSupport e W) (ha : onSupport e A)
    (cup : D ⟶ P) (sectionMap : P ⟶ A) (b : W ⟶ A)
    (model : D ⟶ W) (localClass : W ⟶ X) (cap : A ⟶ Y)
    (comm : b ≫ cap = localClass ≫ e)
    (natural : cup ≫ sectionMap = model ≫ b)
    (vanish : 𝟙 P = 0) : model ≫ localClass = 0 := by
  obtain ⟨localCap,hcap,_⟩ := ha cap
  apply retained_class cup sectionMap model b localCap localClass natural _ vanish
  exact supported_natural hw b localClass localCap cap hcap comm

theorem localized_detection {e : X ⟶ Y} (hw : onSupport e W) (ha : onSupport e A)
    (cup : D ⟶ P) (sectionMap : P ⟶ A) (b : W ⟶ A)
    (model : D ⟶ W) (localClass : W ⟶ X) (cap : A ⟶ Y)
    (comm : b ≫ cap = localClass ≫ e)
    (natural : cup ≫ sectionMap = model ≫ b)
    (detect : model ≫ localClass ≠ 0) : 𝟙 P ≠ 0 := by
  intro vanish
  exact detect (localized_index hw ha cup sectionMap b model localClass cap comm natural vanish)


end QV.Index
