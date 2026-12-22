import Mathlib.CategoryTheory.Adjunction.FullyFaithful

noncomputable section
namespace QV.Restricted

open CategoryTheory

universe v u v' u'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

/- A natural endomorphism of the identity is central. A one-sided
inverse at an object therefore suffices. -/
theorem central_split (t : 𝟭 D ⟶ 𝟭 D) (Y : D)
    (s : Y ⟶ Y) (h : s ≫ t.app Y = 𝟙 Y) :
    IsIso (t.app Y) := by
  have z : s ≫ t.app Y = t.app Y ≫ s := t.naturality s
  exact ⟨s, z.symm.trans h, h⟩

theorem central_transport (t : 𝟭 D ⟶ 𝟭 D) {X Y : D}
    (e : X ≅ Y) (i : IsIso (t.app X)) : IsIso (t.app Y) := by
  have z : e.hom ≫ t.app Y = t.app X ≫ e.hom := t.naturality e.hom
  have r : t.app Y = e.inv ≫ t.app X ≫ e.hom := by
    rw [← z, Iso.inv_hom_id_assoc]
  rw [r]
  infer_instance

variable {F : C ⥤ D} {R : D ⥤ C}

/-- No compatibility of the given isomorphism with either triangle
of the adjunction is required. -/
theorem counit_from_diagonal (a : F ⊣ R) (d : R ⋙ F ≅ 𝟭 D) (Y : D) :
    IsIso (a.counit.app Y) := by
  let t := d.inv ≫ a.counit
  have split (X : C) : IsIso (t.app (F.obj X)) := by
    apply central_split t _ (F.map (a.unit.app X) ≫ d.hom.app (F.obj X))
    simp [t]
  have i : IsIso (t.app Y) := central_transport t (d.app Y) (split (R.obj Y))
  have eq : a.counit.app Y = d.hom.app Y ≫ t.app Y := by simp [t]
  rw [eq]
  exact IsIso.comp_isIso

theorem quotient_counit (a : F ⊣ R) (d : R ⋙ F ≅ 𝟭 D) :
    IsIso a.counit := by
  have := fun Y => counit_from_diagonal a d Y
  apply NatIso.isIso_of_isIso_app

end QV.Restricted
