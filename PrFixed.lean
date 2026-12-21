import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Vanishing of fixed vectors on subquotients, including nonsemisimple
actions. The second lemma handles invariants and coinvariants together. -/
noncomputable section
namespace QV.Principal
open Module

variable {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem subobject_avoids (A : End K U) (B : End K V) (j : U →ₗ[K] V)
    (hj : Function.Injective j) (he : ∀ u, B (j u) = j (A u))
    (hb : Function.Injective (B - 1 : End K V)) :
    Function.Injective (A - 1 : End K U) := by
  intro x y h
  apply hj
  apply hb
  simp only [LinearMap.sub_apply, End.one_apply, he, ← map_sub]
  exact congrArg j h

theorem quotient_surjects (A : End K U) (B : End K W) (p : U →ₗ[K] W)
    (hp : Function.Surjective p) (he : ∀ u, B (p u) = p (A u))
    (ha : Function.Surjective (A - 1 : End K U)) :
    Function.Surjective (B - 1 : End K W) := by
  intro w
  obtain ⟨u, rfl⟩ := hp w
  obtain ⟨v, hv⟩ := ha u
  refine ⟨p v, ?_⟩
  rw [LinearMap.sub_apply, End.one_apply, he, ← map_sub]
  exact congrArg p hv

theorem subquotient_bijective [FiniteDimensional K V]
    (A : End K U) (B : End K V) (C : End K W)
    (j : U →ₗ[K] V) (p : U →ₗ[K] W)
    (hj : Function.Injective j) (hp : Function.Surjective p)
    (he : ∀ u, B (j u) = j (A u)) (hf : ∀ u, C (p u) = p (A u))
    (hb : Function.Injective (B - 1 : End K V)) :
    Function.Bijective (C - 1 : End K W) := by
  let : FiniteDimensional K U := FiniteDimensional.of_injective j hj
  let : FiniteDimensional K W := FiniteDimensional.of_surjective p hp
  have h := subobject_avoids A B j hj he hb
  have s := quotient_surjects A C p hp hf (LinearMap.surjective_of_injective h)
  exact ⟨LinearMap.injective_iff_surjective.mpr s, s⟩

theorem no_fixed_subquotient [FiniteDimensional K V]
    (A : End K U) (B : End K V) (C : End K W)
    (j : U →ₗ[K] V) (p : U →ₗ[K] W)
    (hj : Function.Injective j) (hp : Function.Surjective p)
    (he : ∀ u, B (j u) = j (A u)) (hf : ∀ u, C (p u) = p (A u))
    (hb : Function.Injective (B - 1 : End K V))
    (w : W) (hw : C w = w) : w = 0 := by
  apply (subquotient_bijective A B C j p hj hp he hf hb).injective
  simp only [map_zero, LinearMap.sub_apply, End.one_apply, hw, sub_self]

end QV.Principal
