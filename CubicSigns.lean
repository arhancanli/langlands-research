import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace QV.Cubic

open Finset Function

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum away from the fixed set has room for at most one pole. -/
theorem away_le (σ : X → X) (a : X → ℤ)
    (ht : ∑ i, a i ≤ 0)
    (hf : -1 ≤ ∑ i ∈ univ.filter (fun i => σ i = i), a i) :
    ∑ i ∈ univ.filter (fun i => σ i ≠ i), a i ≤ 1 := by
  have h := sum_filter_add_sum_filter_not univ (fun i => σ i = i) a
  change (∑ i ∈ univ.filter (fun i => σ i = i), a i) +
      (∑ i ∈ univ.filter (fun i => σ i ≠ i), a i) = ∑ i, a i at h
  omega

theorem orbit_pair (σ : X → X) (hinv : Involutive σ) (a : X → ℤ)
    (he : ∀ i, a (σ i) = a i) (hp : ∀ i, σ i ≠ i → 0 ≤ a i)
    (i : X) (hi : σ i ≠ i) :
    2*a i ≤ ∑ j ∈ univ.filter (fun j => σ j ≠ j), a j := by
  let s := univ.filter (fun j => σ j ≠ j)
  have hu : σ i ∈ s := mem_filter.mpr ⟨mem_univ _, fun h => hi (hinv.injective h)⟩
  have hv : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hs : ({σ i, i} : Finset X) ⊆ s := insert_subset hu (singleton_subset_iff.mpr hv)
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := a) (fun j hj _ => hp j (mem_filter.mp hj).2)
  simpa only [sum_pair hi,he,two_mul,s] using h

theorem only_fixed (σ : X → X) (hinv : Involutive σ) (a : X → ℤ)
    (he : ∀ i, a (σ i) = a i) (hp : ∀ i, σ i ≠ i → 0 ≤ a i)
    (ht : ∑ i, a i ≤ 0)
    (hf : -1 ≤ ∑ i ∈ univ.filter (fun i => σ i = i), a i) :
    ∀ i, σ i ≠ i → a i = 0 := by
  intro i hi
  have h := orbit_pair σ hinv a he hp i hi
  have := away_le σ a ht hf
  have := hp i hi
  omega


end QV.Cubic
