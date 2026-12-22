import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-! Successive tensor tests through a finite tower of exact triangles.

A map from a test object to the unit acts by a natural transformation
from its tensor functor to the identity. We work directly with such
transformations, keeping an explicit bracketing of their products. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace QV.Enhancement
universe v u
variable {C : Type u} [Category.{v} C]

structure Test (C : Type u) [Category.{v} C] where
  F : C ⥤ C
  η : F ⟶ 𝟭 C

def Test.follow (T S : Test C) : Test C where
  F := T.F ⋙ S.F
  η := {
    app := fun X => S.F.map (T.η.app X) ≫ S.η.app X
    naturality := by
      intro X Y f
      change S.F.map (T.F.map f) ≫ S.F.map (T.η.app Y) ≫ S.η.app Y =
        (S.F.map (T.η.app X) ≫ S.η.app X) ≫ f
      rw [← Category.assoc, ← S.F.map_comp, T.η.naturality,
        S.F.map_comp, Category.assoc, Category.assoc]
      exact congrArg (S.F.map (T.η.app X) ≫ ·) (S.η.naturality f)
  }

/-- A nonempty product of all tests in [a,b), in order. -/
inductive Run (W : ℕ → Test C) : ℕ → ℕ → Test C → Prop
  | step (n : ℕ) : Run W n (n + 1) (W n)
  | join {a b c : ℕ} {T S : Test C} :
      Run W a b T → Run W b c S → Run W a c (T.follow S)

theorem Run.strict {W : ℕ → Test C} {a b : ℕ} {T : Test C} (h : Run W a b T) :
    a < b := by
  induction h with
  | step n => exact Nat.lt_succ_self n
  | join _ _ ih jh => exact lt_trans ih jh

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

theorem kill_triangle (Δ : Triangle C) (hΔ : Δ ∈ distTriang C)
    (T S : Test C) (hT : T.η.app Δ.obj₃ = 0) (hS : S.η.app Δ.obj₁ = 0) :
    (T.follow S).η.app Δ.obj₂ = 0 := by
  have h : T.η.app Δ.obj₂ ≫ Δ.mor₂ = 0 := by
    change T.η.app Δ.obj₂ ≫ (𝟭 C).map Δ.mor₂ = 0
    rw [← T.η.naturality, hT, comp_zero]
  obtain ⟨g, hg⟩ := Δ.coyoneda_exact₂ hΔ _ h
  change S.F.map (T.η.app Δ.obj₂) ≫ S.η.app Δ.obj₂ = 0
  have hn : S.F.map Δ.mor₁ ≫ S.η.app Δ.obj₂ = S.η.app Δ.obj₁ ≫ Δ.mor₁ :=
    S.η.naturality Δ.mor₁
  rw [hg, S.F.map_comp, Category.assoc, hn, hS, zero_comp, comp_zero]

def Eventual (W : ℕ → Test C) (X : C) : Prop :=
  ∀ a, ∃ b T, Run W a b T ∧ T.η.app X = 0

theorem eventual_triangle (W : ℕ → Test C)
    (Δ : Triangle C) (hΔ : Δ ∈ distTriang C)
    (lo : Eventual W Δ.obj₁) (hi : Eventual W Δ.obj₃) : Eventual W Δ.obj₂ := by
  intro a
  obtain ⟨b, T, h1, h2⟩ := hi a
  obtain ⟨c, S, h3, h4⟩ := lo b
  exact ⟨c, T.follow S, h1.join h3, kill_triangle Δ hΔ T S h2 h4⟩

/-- A finite filtration by distinguished triangles with prescribed layers. -/
inductive Tower (P : C → Prop) : C → Prop
  | layer (X : C) : P X → Tower P X
  | extension (Δ : Triangle C) (hΔ : Δ ∈ distTriang C) :
      Tower P Δ.obj₁ → Tower P Δ.obj₃ → Tower P Δ.obj₂

theorem eventual_tower (W : ℕ → Test C) (P : C → Prop)
    (h : ∀ X, P X → Eventual W X) {Y : C} (t : Tower P Y) :
    Eventual W Y := by
  induction t with
  | layer X hx => exact h X hx
  | extension Δ hΔ _ _ ih jh => exact eventual_triangle W Δ hΔ ih jh

end QV.Enhancement
