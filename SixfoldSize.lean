import SixfoldOverlap
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Sixfold

open Finset

variable {ι K L : Type*} [DecidableEq ι] [Fintype ι] [CommGroup K] [AddCancelCommMonoid L]

omit [DecidableEq ι] [Fintype ι] in
theorem small_block (w : ι → ℝ) (s : Finset ι)
    (h : ∀ i, -1 < w i ∧ w i < 1) (hc : s.card ≤ 1) :
    -1 < ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i < 1 := by
  rcases Nat.eq_zero_or_pos s.card with hz | hz
  · simp [card_eq_zero.mp hz]
  obtain ⟨u,hu⟩ := card_eq_one.mp (show s.card = 1 by omega)
  simpa [hu] using h u

/-- Weights here are twice the logarithms to the residue base. -/
theorem large_overlap (w : ι → ℝ) (s t : Finset ι)
    (h : ∀ i, -1 < w i ∧ w i < 1) (htot : ∑ i, w i = 0)
    (h6 : Fintype.card ι = 6) (hs : s.card = 3) (ht : t.card = 3)
    (hu : 1 ≤ ∑ i ∈ s, w i) (hv : 1 ≤ ∑ i ∈ t, w i) : (s \ t).card ≤ 1 := by
  by_contra! hf
  have hi : (s ∩ t).card ≤ 1 := by
    have := card_sdiff_add_card_inter s t
    omega
  have ho : (s ∪ t)ᶜ.card ≤ 1 := by
    have := card_union_add_card_inter s t
    rw [card_compl]
    omega
  have h1 := (small_block w (s ∩ t) h hi).2
  have h2 := (small_block w (s ∪ t)ᶜ h ho).1
  have h3 := sum_sdiff (f := w) (subset_univ (s ∪ t))
  change ∑ i ∈ (s ∪ t)ᶜ, w i + ∑ i ∈ s ∪ t, w i = ∑ i, w i at h3
  have h4 := sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  linarith

theorem large_triples (w : ι → ℝ) (x : ι → K) (s t : Finset ι) (g : K → L)
    (h : ∀ i, -1 < w i ∧ w i < 1) (htot : ∑ i, w i = 0)
    (h6 : Fintype.card ι = 6) (hs : s.card = 3) (ht : t.card = 3)
    (hu : 1 ≤ ∑ i ∈ s, w i) (hv : 1 ≤ ∑ i ∈ t, w i)
    (hp : ∏ i ∈ s, x i = ∏ i ∈ t, x i) :
    ∑ i ∈ s, g (x i) = ∑ i ∈ t, g (x i) :=
  exchange x s t g (hs.trans ht.symm) (large_overlap w s t h htot h6 hs ht hu hv) hp

theorem both_positive (w : ι → ℝ) (s : Finset ι)
    (h : ∀ i, -1 < w i ∧ w i < 1) (hs : s.card = 2)
    (hu : 1 ≤ ∑ i ∈ s, w i) :
    s ⊆ univ.filter (fun i => 0 < w i) := by
  intro i hi
  have hm : (s.erase i).card ≤ 1 := by rw [card_erase_of_mem hi,hs]
  have h1 := (small_block w _ h hm).2
  have h2 := add_sum_erase s w hi
  exact mem_filter.mpr ⟨mem_univ _,by linarith⟩

theorem large_pairs (w : ι → ℝ) (x : ι → K) (s t : Finset ι) (g : K → L)
    (h : ∀ i, -1 < w i ∧ w i < 1)
    (h3 : (univ.filter (fun i => 0 < w i)).card ≤ 3)
    (hs : s.card = 2) (ht : t.card = 2)
    (hu : 1 ≤ ∑ i ∈ s, w i) (hv : 1 ≤ ∑ i ∈ t, w i)
    (hp : ∏ i ∈ s, x i = ∏ i ∈ t, x i) :
    ∑ i ∈ s, g (x i) = ∑ i ∈ t, g (x i) := by
  apply exchange x s t g (hs.trans ht.symm) _ hp
  have hc := card_le_card (union_subset (both_positive w s h hs hu) (both_positive w t h ht hv))
  have := card_sdiff_add_card s t
  omega

end QV.Sixfold
