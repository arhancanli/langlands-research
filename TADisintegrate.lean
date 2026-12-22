import TAOrbit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Disintegrating a nonnegative measurable function over the selected
representatives. The stabilizer is allowed to vary with the parameter. -/
noncomputable section
open Set MeasureTheory MulAction
open scoped ENNReal
namespace QV.TypeA
variable {X : Type*} (L : Type*) [Group L] [MulAction L X] (D : Set X)

def weight (x : X) : ℝ≥0∞ :=
  ∑' l : L, D.indicator (fun _ => (1 : ℝ≥0∞)) (l • x)

theorem weight_inv (x : X) (l : L) : weight L D (l • x) = weight L D x := by
  simp only [weight,← mul_smul]
  exact (Equiv.mulRight l).tsum_eq (fun a => D.indicator (fun _ => (1 : ℝ≥0∞)) (a • x))

theorem weight_stabilizer (x : X) (hx : x ∈ D)
    (hD : ∀ l : L, l • x ∈ D → l • x = x) [Fintype (stabilizer L x)] :
    weight L D x = Fintype.card (stabilizer L x) := by
  let S := (stabilizer L x : Set L)
  have e (l : L) :
      D.indicator (fun _ => (1 : ℝ≥0∞)) (l • x) = S.indicator (fun _ => 1) l := by
    by_cases h : l • x ∈ D
    · rw [indicator_of_mem h,indicator_of_mem (show l ∈ S from mem_stabilizer_iff.mpr (hD l h))]
    rw [indicator_of_notMem h,indicator_of_notMem]
    intro hl
    exact h ((mem_stabilizer_iff.mp hl).symm ▸ hx)
  unfold weight
  simp_rw [e]
  rw [← tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
  change (∑' _ : stabilizer L x, (1 : ℝ≥0∞)) = _
  simp [tsum_fintype]

variable {L D} {r : X → ℕ} {c : X → ℝ}

theorem domain_weight (hc : Function.Injective c)
    (h : ∀ n : ℕ, (overlap r L n).Finite) (x : X) :
    weight L (domain r c L) x ≠ 0 ∧ weight L (domain r c L) x ≠ ∞ := by
  obtain ⟨a,ha⟩ := domain_exists r c h x
  let _ : Fintype (stabilizer L (a • x)) := (finite_stabilizer r h (a • x)).fintype
  rw [← weight_inv L _ x a, weight_stabilizer L _ _ ha (fun l => domain_unique r c hc l ha)]
  exact ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero,ENNReal.natCast_ne_top _⟩

variable [Countable L] [MeasurableSpace X] {μ : Measure X}
   (ha : ∀ l : L, MeasurePreserving (fun x : X => l • x) μ μ)

theorem measurable_weight (hD : MeasurableSet D)
    (hm : ∀ l : L, Measurable (fun x : X => l • x)) : Measurable (weight L D) :=
  Measurable.tsum fun l => (measurable_const.indicator hD).comp (hm l)

include ha in
theorem weighted_integral (hD : MeasurableSet D) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, weight L D x * f x ∂μ) =
      ∫⁻ x in D, ∑' l : L, f (l⁻¹ • x) ∂μ := by
  let F : L → X → ℝ≥0∞ := fun l x => D.indicator (fun _ => 1) (l • x) * f x
  have hm (l : L) : Measurable (F l) :=
    ((measurable_const.indicator hD).comp (ha l).measurable).mul hf
  simp only [weight,← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun l => (hm l).aemeasurable),
      lintegral_tsum (f := fun l : L => fun x => f (l⁻¹ • x)) (fun l => (hf.comp (ha l⁻¹).measurable).aemeasurable)]
  refine tsum_congr fun l => ?_
  rw [← (ha l⁻¹).lintegral_comp (hm l),← lintegral_indicator hD]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D <;> simp [F,hx]

include ha in
theorem orbit_integral (hr : Measurable r) (hc : Measurable c) (hi : Function.Injective c)
    (h : ∀ n : ℕ, (overlap r L n).Finite) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x in domain r c L, ∑' l : L,
      f (l⁻¹ • x) / weight L (domain r c L) x ∂μ := by
  have hD := domain_measurable r c hr hc (fun l => (ha l).measurable)
  have hm := measurable_weight hD (fun l => (ha l).measurable)
  have he := weighted_integral ha hD (hf.div hm)
  have hw (x : X) : weight L (domain r c L) x *
        (f x / weight L (domain r c L) x) = f x :=
    ENNReal.mul_div_cancel (domain_weight hi h x).1 (domain_weight hi h x).2
  simpa only [Pi.div_apply,hw,weight_inv] using he
end QV.TypeA
