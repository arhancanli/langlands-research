import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
namespace QV.Sweep

/-! Comparison only on a diagram of test vectors suffices.
The same line and line automorphism serve in every degree. -/

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ι : Type*}

def evaluate (v : V) : k →ₗ[k] V := LinearMap.id.smulRight v

theorem at_one (v : V) : evaluate (k := k) v 1 = v := by simp [evaluate]

theorem line_nonzero (T : k ≃ₗ[k] k) : T 1 ≠ 0 := by simp

theorem scalar_compare (v : ι → V)
    (gen : Submodule.span k (Set.range v) = ⊤)
    (F G : V →ₗ[k] W) (T : k ≃ₗ[k] k)
    (h : ∀ i, G.comp (evaluate (v i)) = (evaluate (F (v i))).comp T.toLinearMap) :
    G = T 1 • F := by
  apply LinearMap.ext_on_range gen
  intro i
  have e := DFunLike.congr_fun (h i) 1
  rw [LinearMap.comp_apply, at_one] at e
  exact e

theorem preserves_nonzero (τ : (V →ₗ[k] W) →ₗ[k] k)
    (v : ι → V) (gen : Submodule.span k (Set.range v) = ⊤)
    (F G : V →ₗ[k] W) (T : k ≃ₗ[k] k)
    (h : ∀ i, G.comp (evaluate (v i)) = (evaluate (F (v i))).comp T.toLinearMap)
    (nz : τ F ≠ 0) : τ G ≠ 0 := by
  rw [scalar_compare v gen F G T h, map_smul, smul_eq_mul]
  exact mul_ne_zero (line_nonzero T) nz

theorem orbit_formula (q : k) (m : ℕ) (T₀ T₁ μ : k)
    (hq : q ≠ 1) (h : (1-q) * (T₀ - q^m*μ) = (1-q)*T₁) :
    T₀ - T₁ = q^m*μ := by
  have e := mul_left_cancel₀ (sub_ne_zero.mpr hq.symm) h
  rw [← e, sub_sub_cancel]

theorem orbit_nonzero (q : k) (m : ℕ) (T₀ T₁ μ : k)
    (hq : q ≠ 1) (hq' : q ≠ 0) (nz : μ ≠ 0)
    (h : (1-q) * (T₀ - q^m*μ) = (1-q)*T₁) :
    T₀ ≠ 0 ∨ T₁ ≠ 0 := by
  by_cases e : T₀ = 0
  · right
    intro e'
    have he := orbit_formula q m T₀ T₁ μ hq h
    rw [e,e',sub_self] at he
    exact mul_ne_zero (pow_ne_zero m hq') nz he.symm
  exact Or.inl e

end QV.Sweep
