import FlagFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! Translation support and integration over an additive subgroup.
The measures need not come from finite sets. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QV.Flags

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]

def incompatible (f e : C(X, ℂ)) : Prop :=
  ∃ (t : X) (a b : ℂ), a * conj b ≠ 1 ∧
    (∀ x, f (x + t) = a * f x) ∧ (∀ x, e (x + t) = b * e x)

omit [CompactSpace X] [IsFiniteMeasure μ] in
theorem no_mode (f e : C(X, ℂ)) (h : incompatible f e) : moment μ f e = 0 := by
  obtain ⟨t,a,b,hab,hf,he⟩ := h
  have h1 : (a * conj b) * moment μ f e = 1 * moment μ f e := by
    rw [one_mul,moment, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := μ)
      (fun x => f x * conj (e x)) t)
    apply integral_congr_ae
    filter_upwards with x
    simp only [hf,he,map_mul]
    ring
  exact (mul_eq_mul_right_iff.mp h1).resolve_left hab

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

theorem no_period (f e : C(X, ℂ)) (t : C(Y,X))
    (ht : ∀ x y, e (x + t y) = e x)
    (hf : ∀ x, (∫ y, f (x + t y) ∂ν) = 0) :
    moment μ f e = 0 := by
  let fn := fun x y => f (x + t y) * conj (e x)
  have hc : Continuous (Function.uncurry fn) := by
    unfold Function.uncurry fn
    fun_prop
  have swap := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := ν)
    hc (HasCompactSupport.of_compactSpace _)
  have hz : ∀ x, (∫ y, fn x y ∂ν) = 0 := by
    intro x
    simp only [fn,integral_mul_const,hf,zero_mul]
  have hm : ∀ y, (∫ x, fn x y ∂μ) = moment μ f e := by
    intro y
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := μ)
      (fun x => f x * conj (e x)) (t y))
    simp only [fn,ht]
  simpa only [hz,hm,integral_zero,integral_const,probReal_univ,one_smul] using swap.symm

theorem modes_detect {T : Type*} {χ : T → C(X, ℂ)} [μ.IsOpenPosMeasure] (h : Family χ)
    (f : C(X, ℂ)) (h0 : ∀ i, incompatible f (χ i) ∨
      ∃ t : C(Y,X), (∀ x y, χ i (x + t y) = χ i x) ∧
        ∀ x, (∫ y, f (x + t y) ∂ν) = 0) : f = 0 := by
  apply h.unique μ
  intro i
  rcases h0 i with hi|⟨t,ht,hf⟩
  · exact no_mode μ f (χ i) hi
  · exact no_period μ ν f (χ i) t ht hf

end QV.Flags
