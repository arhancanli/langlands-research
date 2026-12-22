import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace QV.Fusion

/- Self-annihilation for the tangent space of a conormal.
The right symplectic space keeps the covector of the leg. -/
open Module
variable {k V A B : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]

def maximalRelation (p : V →ₗ[k] A) (q : V →ₗ[k] B)
    (w : A ≃ₗ[k] Dual k A) (u : B ≃ₗ[k] Dual k B) :=
  ∀ a b, (∀ z, w a (p z) = u b (q z)) ↔ ∃ z, p z = a ∧ q z = b

theorem left_submersion {p : V →ₗ[k] A} {q : V →ₗ[k] B}
    {w : A ≃ₗ[k] Dual k A} {u : B ≃ₗ[k] Dual k B}
    (h : maximalRelation p q w u) (hi : Function.Injective q) :
    Function.Surjective p := by
  apply LinearMap.dualMap_injective_iff.mp
  intro f g he
  obtain ⟨a,ha⟩ := w.surjective (f - g)
  have hz : ∀ z, w a (p z) = u 0 (q z) := by
    intro z
    have hfg : f (p z) = g (p z) := DFunLike.congr_fun he z
    rw [ha,LinearMap.sub_apply,hfg,sub_self,map_zero,LinearMap.zero_apply]
  obtain ⟨z, hp, hq⟩ := (h a 0).mp hz
  have ez : z = 0 := hi (hq.trans (map_zero q).symm)
  apply sub_eq_zero.mp
  rw [← ha, ← hp, ez, map_zero, map_zero]

theorem right_immersion {p : V →ₗ[k] A} {q : V →ₗ[k] B}
    {w : A ≃ₗ[k] Dual k A} {u : B ≃ₗ[k] Dual k B}
    (h : maximalRelation p q w u) (hj : ∀ z, p z = 0 → q z = 0 → z = 0)
    (hs : Function.Surjective p) : Function.Injective q := by
  intro x y he
  have e : q (x - y) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply hj _ _ e
  apply w.injective
  rw [map_zero]
  ext a
  obtain ⟨z,rfl⟩ := hs a
  have hz := (h (p (x - y)) 0).mpr ⟨x - y, rfl, e⟩ z
  rw [hz,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

theorem fixed_base_lift {p : V →ₗ[k] A × A} {q : V →ₗ[k] B}
    {w : (A × A) ≃ₗ[k] Dual k (A × A)} {u : B ≃ₗ[k] Dual k B}
    (h : maximalRelation p q w u) (hi : Function.Injective q) (a : A) :
    ∃ z, (p z).1 = 0 ∧ (p z).2 = a := by
  obtain ⟨z,hz⟩ := left_submersion h hi (0,a)
  exact ⟨z, by rw [hz], by rw [hz]⟩

theorem sufficient_extra_probe {p : V →ₗ[k] A} {q : V →ₗ[k] B}
    {w : A ≃ₗ[k] Dual k A} {u : B ≃ₗ[k] Dual k B}
    (h : maximalRelation p q w u) {C : Type*} [AddCommGroup C] [Module k C]
    (probe : V →ₗ[k] C) (hr : ∀ z, q z = 0 → probe z = 0)
    (hker : ∀ z, q z = 0 → probe z = 0 → z = 0) : Function.Surjective p := by
  apply left_submersion h
  intro x y he
  have e : q (x - y) = 0 := by rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp (hker (x - y) e (hr (x - y) e))

end QV.Fusion
