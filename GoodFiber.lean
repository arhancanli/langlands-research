import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace QV.Good

open scoped TensorProduct
open TensorProduct

/- On graded cohomology over the coefficient field an invertible
multiplication and its unit give this test without any finite
dimension assumption. We forget the grading in the calculation. -/
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (u : V) (m : V ⊗[k] V →ₗ[k] V)

theorem unit_switch (hm : Function.Injective m)
    (left : ∀ x, m (u ⊗ₜ[k] x) = x) (right : ∀ x, m (x ⊗ₜ[k] u) = x) (x : V) :
    u ⊗ₜ[k] x = x ⊗ₜ[k] u :=
  hm ((left x).trans (right x).symm)

theorem unit_scalar (hm : Function.Injective m)
    (left : ∀ x, m (u ⊗ₜ[k] x) = x) (right : ∀ x, m (x ⊗ₜ[k] u) = x)
    (d : V →ₗ[k] k) (hd : d u = 1) (x : V) : x = d x • u := by
  have h := congrArg (fun z => TensorProduct.lid k V
      (TensorProduct.map d (LinearMap.id : V →ₗ[k] V) z))
      (unit_switch u m hm left right x)
  simpa [hd] using h

theorem unit_nz [Nontrivial V]
    (left : ∀ x, m (u ⊗ₜ[k] x) = x) : u ≠ 0 := by
  intro hu
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  exact hx (by simpa [hu] using (left x).symm)

theorem unit_bijective [Nontrivial V] (hm : Function.Injective m)
    (left : ∀ x, m (u ⊗ₜ[k] x) = x) (right : ∀ x, m (x ⊗ₜ[k] u) = x) :
    Function.Bijective (fun c : k => c • u) := by
  have hu := unit_nz u m left
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one k hu
  constructor
  · intro a b hab
    have h := congrArg d hab
    simpa [hd] using h
  · intro x
    exact ⟨d x, (unit_scalar u m hm left right d hd x).symm⟩

end QV.Good
