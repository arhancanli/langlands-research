import Mathlib.Analysis.Fourier.AddCircle

/-! Fourier uniqueness on the compact quotients used in the argument.
Only separation, pointwise products, conjugation, and full support of the
finite Borel measure are needed. This includes infinite compact spaces. -/
noncomputable section
open MeasureTheory Algebra Submodule Set
open scoped ComplexConjugate InnerProductSpace
namespace QV.Flags

variable {X T : Type*} [TopologicalSpace X] [CompactSpace X]

structure Family (χ : T → C(X, ℂ)) : Prop where
  one : 1 ∈ range χ
  product : ∀ i j, χ i * χ j ∈ range χ
  closedStar : ∀ i, star (χ i) ∈ range χ
  separates : ∀ x y : X, x ≠ y → ∃ i, χ i x ≠ χ i y

variable {χ : T → C(X, ℂ)}

def Family.algebra (h : Family χ) : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range χ)
  star_mem' := by
    change Algebra.adjoin ℂ (range χ) ≤ star (Algebra.adjoin ℂ (range χ))
    apply adjoin_le
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin (h.closedStar i)

omit [CompactSpace X] in
theorem Family.spans (h : Family χ) :
    h.algebra.toSubalgebra.toSubmodule = span ℂ (range χ) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) h.one ?_ hx
  rintro _ _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact h.product i j

theorem Family.dense (h : Family χ) : (span ℂ (range χ)).topologicalClosure = ⊤ := by
  have hs : h.algebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := h.separates x y hxy
    exact ⟨_,⟨χ i,subset_adjoin ⟨i,rfl⟩,rfl⟩,hi⟩
  rw [← h.spans]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

theorem Family.annihilator (h : Family χ) (L : C(X, ℂ) →L[ℂ] ℂ)
    (hL : ∀ i, L (χ i) = 0) (f : C(X, ℂ)) : L f = 0 := by
  have hs : span ℂ (range χ) ≤ LinearMap.ker L.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hL i
  have hk := Submodule.topologicalClosure_minimal _ hs L.isClosed_ker
  rw [h.dense] at hk
  exact hk (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ C(X, ℂ)))

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def moment (f e : C(X, ℂ)) : ℂ := ∫ x, f x * conj (e x) ∂μ

theorem Family.unique [μ.IsOpenPosMeasure] (h : Family χ) (f : C(X, ℂ))
    (hf : ∀ i, moment μ f (χ i) = 0) : f = 0 := by
  let J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let L := (innerSL ℂ (J f)).comp J
  have hL : ∀ i, L (χ i) = 0 := by
    intro i
    change ⟪J f, J (χ i)⟫_ℂ = 0
    rw [inner_eq_zero_symm]
    exact (MeasureTheory.ContinuousMap.inner_toLp μ (χ i) f).trans (hf i)
  have hg : ⟪J f, J f⟫_ℂ = 0 := h.annihilator L hL f
  have hz := inner_self_eq_zero.mp hg
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ (hz.trans (map_zero J).symm)

end QV.Flags
