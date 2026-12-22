import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Direct

/-! Scalar measure comparisons to recover individual central fibres,
and the vanishing of the orthogonal complement in a graph norm. -/
open MeasureTheory
open scoped InnerProductSpace
variable {X I V : Type*} [MeasurableSpace X] {μ : Measure X}

theorem compare_every_character [TopologicalSpace X] [μ.IsOpenPosMeasure]
    (f g : X → ℂ) (hf : Continuous f) (hg : Continuous g)
    (if' : Integrable f μ) (ig : Integrable g μ)
    (h : ∀ s, MeasurableSet s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    f = g := by
  apply (hf.ae_eq_iff_eq (μ := μ) hg).mp
  exact Integrable.ae_eq_of_forall_setIntegral_eq _ _ if' ig fun s hs _ => h s hs

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem graph_orthogonal (T : V →ₗ[ℂ] V) (z : V) (u : I → V)
    (spans : z ∈ Submodule.span ℂ (Set.range u))
    (h : ∀ i, ⟪z, u i⟫_ℂ + ⟪T z, T (u i)⟫_ℂ = 0) : z = 0 := by
  have aux : ∀ w ∈ Submodule.span ℂ (Set.range u),
        ⟪z, w⟫_ℂ + ⟪T z, T w⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      rw [map_add, inner_add_right, inner_add_right, add_add_add_comm, h₁, h₂, add_zero]
    | smul a x _ hx =>
      rw [map_smul, inner_smul_right, inner_smul_right, ← mul_add, hx, mul_zero]
  have r := congrArg (fun t : ℂ => RCLike.re t) (aux z spans)
  simp only [map_add, inner_self_eq_norm_sq, map_zero] at r
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T z‖])

theorem graph_total [Countable I] (T : X → V →ₗ[ℂ] V)
    (u : I → X → V) (z : X → V)
    (spans : ∀ᵐ x ∂μ, z x ∈ Submodule.span ℂ (Set.range fun i => u i x))
    (integrable : ∀ i, Integrable
      (fun x => ⟪z x, u i x⟫_ℂ + ⟪T x (z x), T x (u i x)⟫_ℂ) μ)
    (h : ∀ i s, MeasurableSet s →
      (∫ x in s, ⟪z x, u i x⟫_ℂ + ⟪T x (z x), T x (u i x)⟫_ℂ ∂μ) = 0) :
    z =ᵐ[μ] 0 := by
  have a : ∀ᵐ x ∂μ, ∀ i, ⟪z x, u i x⟫_ℂ + ⟪T x (z x), T x (u i x)⟫_ℂ = 0 :=
    ae_all_iff.mpr fun i => (integrable i).ae_eq_zero_of_forall_setIntegral_eq_zero
      fun s hs _ => h i s hs
  filter_upwards [spans, a] with x hs ha
  exact graph_orthogonal (T x) (z x) (fun i => u i x) hs ha

end QV.Direct
