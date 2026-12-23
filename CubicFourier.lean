import CubicSigns
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace QV.Cubic

open Finset Function

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Orders (σ : X → X) (a : X → ℤ) : Prop where
  dual : Involutive σ
  even : ∀ i, a (σ i) = a i
  outside : ∀ i, σ i ≠ i → 0 ≤ a i
  inside : ∀ i, σ i = i → a i ≤ 0
  top : ∑ i, a i ≤ 0
  fixed : -1 ≤ ∑ i ∈ univ.filter (fun i => σ i = i), a i

variable {σ : X → X} {a : X → ℤ} (h : Orders σ a)
include h

theorem away_zero (i : X) (hi : σ i ≠ i) : a i = 0 :=
  only_fixed σ h.dual a h.even h.outside h.top h.fixed i hi

theorem pole_nonpositive (i : X) : a i ≤ 0 := by
  by_cases hi : σ i=i
  · exact h.inside i hi
  · exact le_of_eq (away_zero h i hi)

theorem total_lower : -1 ≤ ∑ i, a i := by
  have hs : ∑ i ∈ univ.filter (fun i => σ i ≠ i), a i = 0 :=
    sum_eq_zero fun i hi => away_zero h i (mem_filter.mp hi).2
  have htot := sum_filter_add_sum_filter_not univ (fun i => σ i = i) a
  have hf := h.fixed
  rw [← htot]
  change -1 ≤ (∑ i ∈ univ.filter (fun i => σ i = i), a i) +
    ∑ i ∈ univ.filter (fun i => σ i ≠ i), a i
  rwa [hs,add_zero]

theorem norm_one : ∑ i, |a i| ≤ 1 := by
  have hr : ∀ i, |a i| = -a i := fun i => abs_of_nonpos (pole_nonpositive h i)
  simp_rw [hr]
  rw [sum_neg_distrib]
  have := total_lower h
  omega

theorem fourier_bound (χ : X → ℂ) (hu : ∀ i, ‖χ i‖ = 1) :
    ‖∑ i, χ i * (a i : ℂ)‖ ≤ 1 := by
  calc
    _ ≤ ∑ i, ‖χ i * (a i : ℂ)‖ := norm_sum_le _ _
    _ = ↑(∑ i, |a i|) := by
      rw [Int.cast_sum]
      exact sum_congr rfl fun i _ => by simp [hu]
    _ ≤ 1 := by exact_mod_cast norm_one h

theorem fourier_identity : (∑ i, (1 : ℂ) * (a i : ℂ)).re ≤ 0 := by
  simp only [one_mul,← Int.cast_sum, Complex.intCast_re]
  exact_mod_cast h.top

end QV.Cubic
