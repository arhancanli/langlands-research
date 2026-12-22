import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The density step with measurable coefficients. We work on one spectral
summand. The finite list of frame coefficients is treated as one normed
vector. Its embedding can vary with the base point and need not have a
uniformly bounded inverse. Only the limit needs an L² bound.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace QV.Projection

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem frame_subsequence (T : X → E → F) (hT : ∀ᵐ x ∂μ, IsEmbedding (T x))
    (f : X → E) (u : ℕ → X → E)
    (h : Tendsto (fun n => eLpNorm ((fun x => T x (u n x)) - (fun x => T x (f x))) 1 μ)
      atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u (s n) x) atTop (𝓝 (f x)) := by
  have hc : TendstoInMeasure μ (fun n x => T x (u n x)) atTop (fun x => T x (f x)) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h
  obtain ⟨s, hs, he⟩ := hc.exists_seq_tendsto_ae
  refine ⟨s, hs, ?_⟩
  filter_upwards [hT, he] with x htx hex
  exact htx.tendsto_nhds_iff.mpr hex

def cut (f u : X → E) : Set X := { x | ‖u x - f x‖ ≤ 1 }

theorem cut_measurable {f u : X → E} (hf : StronglyMeasurable f)
    (hu : StronglyMeasurable u) : MeasurableSet (cut f u) :=
  measurableSet_le (hu.sub hf).norm.measurable measurable_const

omit [MeasurableSpace X] in
theorem cut_sq (f u : X → E) (x : X) :
    ‖(cut f u).indicator u x - f x‖ ^ 2 ≤ 1 + ‖f x‖ ^ 2 := by
  by_cases h : x ∈ cut f u
  · rw [Set.indicator_of_mem h]
    have hx : ‖u x - f x‖ ≤ 1 := h
    exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [Set.indicator_of_notMem h, zero_sub, norm_neg]
    exact le_add_of_nonneg_left zero_le_one

omit [MeasurableSpace X] in
theorem cut_convergence {f : X → E} {u : ℕ → X → E} {x : X}
    (h : Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ‖(cut f (u n)).indicator (u n) x - f x‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hsq : Tendsto (fun n => ‖u n x - f x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hzero.pow 2
  apply hsq.congr'
  filter_upwards [hzero.eventually_lt_const zero_lt_one] with n hn
  have hmem : x ∈ cut f (u n) := hn.le
  rw [Set.indicator_of_mem hmem]

variable [IsFiniteMeasure μ]

theorem cut_integral {f : X → E} {u : ℕ → X → E}
    (hf : StronglyMeasurable f) (hsq : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hu : ∀ n, StronglyMeasurable (u n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, ‖(cut f (u n)).indicator (u n) x - f x‖ ^ 2 ∂μ)
      atTop (𝓝 (0 : ℝ)) := by
  let g (n : ℕ) (x : X) := ‖(cut f (u n)).indicator (u n) x - f x‖ ^ 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    ((((hu n).indicator (cut_measurable hf (hu n))).sub hf).norm.pow 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ 1 + ‖f x‖^2 := by
    filter_upwards with x
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact cut_sq f (u n) x
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [h] with x hx
    exact cut_convergence hx
  have hh := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun x => 1 + ‖f x‖^2) hmeas ((integrable_const _).add hsq) hb hl
  simpa only [integral_zero] using hh

/-- Finite-dimensional frame convergence gives actual spectral cutoffs
converging in squared mean. There is no norm control on the uncut sequence. -/
theorem trimmed_sequence (T : X → E → F) (hT : ∀ᵐ x ∂μ, IsEmbedding (T x))
    (f : X → E) (hf : StronglyMeasurable f) (hsq : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (u : ℕ → X → E) (hu : ∀ n, StronglyMeasurable (u n))
    (h : Tendsto (fun n => eLpNorm ((fun x => T x (u n x)) - (fun x => T x (f x))) 1 μ)
      atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℕ → Set X, (∀ n, MeasurableSet (B n)) ∧
      Tendsto (fun n => ∫ x, ‖(B n).indicator (u (s n)) x - f x‖ ^ 2 ∂μ)
        atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨s, hmono, hs⟩ := frame_subsequence T hT f u h
  exact ⟨s, hmono, fun n => cut f (u (s n)), fun _ => cut_measurable hf (hu _),
    cut_integral (u := fun n => u (s n)) hf hsq (fun n => hu _) hs⟩

/-- A closed space stable under spectral projections contains the target.
The closure premise is the sequential definition for the squared distance. -/
theorem frame_density (T : X → E → F) (hT : ∀ᵐ x ∂μ, IsEmbedding (T x))
    (W : Set (X → E))
    (hW : ∀ v ∈ W, ∀ B : Set X, MeasurableSet B → B.indicator v ∈ W)
    (f : X → E) (hf : StronglyMeasurable f) (hsq : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hclosed : ∀ v : ℕ → X → E, (∀ n, v n ∈ W) →
      Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) → f ∈ W)
    (u : ℕ → X → E) (hu : ∀ n, StronglyMeasurable (u n)) (hw : ∀ n, u n ∈ W)
    (h : Tendsto (fun n => eLpNorm ((fun x => T x (u n x)) - (fun x => T x (f x))) 1 μ)
      atTop (𝓝 0)) : f ∈ W := by
  obtain ⟨s, _, B, hB, ht⟩ := trimmed_sequence T hT f hf hsq u hu h
  exact hclosed _ (fun n => hW _ (hw (s n)) _ (hB n)) ht

end QV.Projection
