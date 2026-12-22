import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Wild

/- The finite-index maps are restriction and corestriction, in
  degree one both over the disc and over its vertical field.
  Only an index prime to p is inverted. -/

variable {K U V W X : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

theorem extension_detection (r : U →ₗ[K] V) (c : V →ₗ[K] U) {m : K} (hm : m ≠ 0)
    (hr : ∀ z, c (r z) = m • z) : Function.Injective r := by
  intro x y h
  have hh := congrArg c h
  rw [hr,hr] at hh
  exact smul_right_injective U hm hh

theorem descend_surjectivity (top : U →ₗ[K] V) (bot : W →ₗ[K] X)
    (r : V →ₗ[K] X) (c : W →ₗ[K] U) (d : X →ₗ[K] V)
    (hc : ∀ w, top (c w) = d (bot w)) {m : K} (hm : m ≠ 0)
    (hr : ∀ z, d (r z) = m • z) (hs : Function.Surjective bot) :
    Function.Surjective top := by
  intro z
  obtain ⟨w,hw⟩ := hs (r z)
  refine ⟨m⁻¹ • c w, ?_⟩
  rw [map_smul,hc,hw,hr,inv_smul_smul₀ hm]

theorem descend_vanishing (r : U →ₗ[K] V) (s : W →ₗ[K] X) (d : X →ₗ[K] W)
    (f : U →ₗ[K] W) (g : V →ₗ[K] X) (hc : ∀ v, s (f v) = g (r v))
    {m : K} (hm : m ≠ 0) (hr : ∀ z, d (s z) = m • z)
    {v : U} (hz : g (r v) = 0) : f v = 0 := by
  apply extension_detection s d hm hr
  rw [hc,hz,map_zero]

end QV.Wild
