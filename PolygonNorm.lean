import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.End

noncomputable section
namespace QV.Polygon

open Finset

variable {R W U Z G J B : Type} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U] [AddCommGroup Z] [Module R Z]

/-- A family of translated quotient maps separates vectors if their
joint kernel cannot be a nonzero proper invariant submodule. -/
theorem translate_separates [Group G]
    (ρ : G →* Module.End R W) (q : W →ₗ[R] U) (hq : q ≠ 0)
    (irr : ∀ S : Submodule R W, (∀ g x, x ∈ S → ρ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (w : W) (h : ∀ g, q (ρ g w) = 0) : w = 0 := by
  let S : Submodule R W := ⨅ g : G, LinearMap.ker (q.comp (ρ g))
  have mem (x : W) : x ∈ S ↔ ∀ g, q (ρ g x) = 0 := by
    simp [S, Submodule.mem_iInf, LinearMap.mem_ker]
  have inv : ∀ g x, x ∈ S → ρ g x ∈ S := by
    intro g x hx
    apply (mem _).mpr
    intro y
    simpa only [map_mul, Module.End.mul_apply] using (mem x).mp hx (y*g)
  rcases irr S inv with he|he
  · have hw := (mem w).mpr h
    rw [he] at hw
    exact hw
  · exfalso
    apply hq
    ext x
    have hx : x ∈ S := he.symm ▸ Submodule.mem_top
    simpa using (mem x).mp hx 1

/-- Finite coset sums preserve the unit ball by the non-archimedean
triangle inequality in its additive subgroup formulation. -/
theorem integral_coset_sum (L : Submodule R W) (ball : Submodule R U)
    (act : G → U → U) (hact : ∀ g v, v ∈ ball → act g v ∈ ball)
    (f : W → U) (hf : ∀ w ∈ L, f w ∈ ball)
    (s : Finset J) (g : J → G) (c : J → W → W)
    (hc : ∀ i ∈ s, ∀ w ∈ L, c i w ∈ L) :
    ∀ w ∈ L, ∑ i ∈ s, act (g i) (f (c i w)) ∈ ball := by
  intro w hw
  exact ball.sum_mem fun i hi => hact _ _ (hf _ (hc i hi _ hw))

/-- A quotient read at the identity sees the scalar and the full
number of cosets, with no division by the index. -/
theorem identity_evaluation (s : Finset J) (T : J → W → W) (e : W →ₗ[R] U)
    (a : R) (h : ∀ i ∈ s, ∀ x, e (T i x) = a • e x) (x : W) :
    e (∑ i ∈ s, T i x) = ((s.card : R) * a) • e x := by
  rw [map_sum, sum_congr rfl (fun i hi => h i hi x), sum_const,
      mul_smul, Nat.cast_smul_eq_nsmul]

theorem nonzero_evaluation (s : Finset J) (T : J → W → W) (ev : W →ₗ[R] R)
    (a : R) (h : ∀ i ∈ s, ∀ x, ev (T i x) = a * ev x)
    (x : W) (hx : ev x = 1) :
    ev (∑ i ∈ s, T i x) = s.card * a := by
  have he := identity_evaluation s T ev a h x
  simpa [hx] using he

end QV.Polygon
