import SATail
import Mathlib.MeasureTheory.Measure.Restrict

/-! The spectral point and the entire countable list of auxiliary
levels must be chosen before the exponent in a denominator is known. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace QV.Simul

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace X]
  {μ : Measure X} {T : E →L[ℂ] E} {v : E} {U : ℕ → Set X}

def tests (μ : Measure X) (T : E →L[ℂ] E) (v : E) (U : ℕ → Set X)
    (P : Set X → E →L[ℂ] F) :=
  ∀ S, MeasurableSet S → ∀ j : ℕ, μ (S ∩ U j) = 0 ↔ P S ((T^j) v) = 0

variable {P : Set X → E →L[ℂ] F}
theorem tail_null (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (ht : tests μ T v U P) (hm : ∀ n, MeasurableSet (U n)) (n : ℕ) :
    μ ((⋃ j : ℕ, U (n+j))ᶜ ∩ U 1) = 0 := by
  let D := (⋃ j : ℕ, U (n+j))ᶜ
  have hd : MeasurableSet D := (MeasurableSet.iUnion fun j => hm (n+j)).compl
  apply (ht D hd 1).mpr
  rw [pow_one]
  apply tail_detection (P D) hT (n := n)
  intro j hj
  apply (ht D hd j).mp
  have h : D ∩ U j = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hj'⟩
    exact hx (mem_iUnion.mpr ⟨j-n, by rwa [Nat.add_sub_of_le hj]⟩)
  rw [h,measure_empty]

theorem frequent_detection (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (ht : tests μ T v U P) (hm : ∀ n, MeasurableSet (U n)) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ U 1 → ∃ j ≥ n, x ∈ U j := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  refine measure_mono_null ?_ (tail_null hT ht hm n)
  intro x hx
  obtain ⟨hx',hn⟩ := not_imp.mp hx
  refine ⟨?_,hx'⟩
  intro hg
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  exact hn ⟨n+i,Nat.le_add_right n i,hi⟩

theorem common_detection {ι : Type*} [Countable ι]
    (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (ht : tests μ T v U P) (hm : ∀ n, MeasurableSet (U n))
    {O : Set X} (ho : μ (O ∩ U 1) ≠ 0)
    {D : ι → ℕ → X → Prop} (hd : ∀ i j, ∀ᵐ x ∂μ, x ∈ U j → D i j x) :
    ∃ x ∈ O, ∀ n : ℕ, ∃ j ≥ n, ∀ i, D i j x := by
  have hh : ∀ᵐ x ∂μ, ∀ i j, x ∈ U j → D i j x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hd i))
  obtain ⟨x,⟨hx,hx'⟩,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ho
    (ae_restrict_of_ae ((frequent_detection hT ht hm).and hh))
  refine ⟨x,hx,fun n => ?_⟩
  obtain ⟨j,hj,hu⟩ := h₁ n hx'
  exact ⟨j,hj,fun i => h₂ i j hu⟩

end QV.Simul
