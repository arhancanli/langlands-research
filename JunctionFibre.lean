import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Expand

noncomputable section
namespace QV.Junction

open MvPolynomial
variable {ι k A : Type*} [Field k] [CommRing A] [Algebra k A]

def scaleVariables (c : ι → k) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => C (c i) * X i

theorem scale_X (c : ι → k) (i : ι) :
    scaleVariables c (X i) = C (c i) * X i := aeval_X _ _

theorem inverse_scale (c : ι → k) (hc : ∀ i, c i ≠ 0) :
    (scaleVariables (fun i => (c i)⁻¹)).comp (scaleVariables c) =
      AlgHom.id k (MvPolynomial ι k) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, scale_X, map_mul, scale_X, AlgHom.id_apply]
  have h : scaleVariables (fun i => (c i)⁻¹) (C (c i)) = C (c i) :=
    (scaleVariables (fun i => (c i)⁻¹)).commutes (c i)
  rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]

theorem scale_injective (c : ι → k) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (scaleVariables c) := by
  have h : Function.LeftInverse (scaleVariables (fun i => (c i)⁻¹))
      (scaleVariables c) := fun f => DFunLike.congr_fun (inverse_scale c hc) f
  exact h.injective

theorem power_independent {a : ι → A} (ha : AlgebraicIndependent k a)
    (f : ℕ) (hf : 0 < f) :
    AlgebraicIndependent k (fun i => a i ^ f) := by
  have h : aeval (R := k) (fun i => a i ^ f) = (aeval a).comp (expand f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [algebraicIndependent_iff_injective_aeval, h]
  intro p q hpq
  exact expand_injective hf (ha hpq)

theorem restricted_independent {a : ι → A} (ha : AlgebraicIndependent k a)
    (c : ι → k) (hc : ∀ i, c i ≠ 0) (f : ℕ) (hf : 0 < f) :
    AlgebraicIndependent k (fun i => algebraMap k A (c i) * a i ^ f) := by
  have h : aeval (R := k) (fun i => algebraMap k A (c i) * a i ^ f) =
      (aeval (fun i => a i ^ f)).comp (scaleVariables c) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scale_X]
  rw [algebraicIndependent_iff_injective_aeval, h]
  intro p q hpq
  exact scale_injective c hc (power_independent ha f hf hpq)

theorem transition_agreement {L : Type*} [CommRing L] (red : A →+* L)
    (f : ℕ) {a b x y e e' : A} (hc : red a = red b) (hu : red x = red y)
    (he : red e = 0) (he' : red e' = 0) :
    red (a * x^f + e) = red (b * y^f + e') := by
  simp only [map_add, map_mul, map_pow, hc, hu, he, he']

theorem contact_under_power (x c : k) (hc : c ≠ 0) (f : ℕ) (hf : 0 < f) :
    c * x ^ f ≠ 0 ↔ x ≠ 0 := by
  simp [hc, hf.ne']

end QV.Junction
