import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace QV.Junction

open Finset

/-- Weak admissibility at the three neighboring vertices forces
    a strict Newton break at a contact of a regular Hodge polygon. -/
theorem contact_break {a b c A B C : ℤ} (ha : a ≤ A)
    (h : b = B) (hc : c ≤ C) (hgap : b-a < c-b) :
    B-A ≤ b-a ∧ c-b ≤ C-B ∧ B-A < C-B := by
  omega

theorem selection_gap {s t : Finset ℕ} {f : ℕ → ℤ}
    (he : s.card = t.card) (a b : ℤ)
    (h₀ : ∀ i ∈ s \ t, f i ≤ a) (h₁ : ∀ i ∈ t \ s, b ≤ f i) :
    ((s \ t).card : ℤ)*(b-a) ≤ (∑ i ∈ t, f i) - ∑ i ∈ s, f i := by
  rw [← sum_sdiff_sub_sum_sdiff, mul_sub]
  have h := sum_le_sum h₀
  have h' := sum_le_sum h₁
  rw [sum_const, nsmul_eq_mul] at h
  rw [sum_const, nsmul_eq_mul, ← card_sdiff_comm he] at h'
  exact sub_le_sub h' h

theorem prefix_gap (f : ℕ → ℤ) (hf : Monotone f) (d : ℕ)
    (s : Finset ℕ) (he : s.card = d+1) :
    ((range (d+1) \ s).card : ℤ) * (f (d+1)-f d) ≤
      (∑ i ∈ s, f i) - ∑ i ∈ range (d+1), f i := by
  refine selection_gap ((card_range _).trans he.symm) _ _ ?_ ?_
  · intro i hi
    exact hf (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1))
  · intro i hi
    exact hf (Nat.le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h)))

theorem prefix_minimum (f : ℕ → ℤ) (hf : Monotone f) (d : ℕ)
    (s : Finset ℕ) (he : s.card = d+1) :
    (∑ i ∈ range (d+1), f i) ≤ ∑ i ∈ s, f i := by
  have h := prefix_gap f hf d s he
  exact sub_nonneg.mp ((mul_nonneg (Int.natCast_nonneg _)
    (sub_nonneg.mpr (hf (Nat.le_succ d)))).trans h)

theorem prefix_unique (f : ℕ → ℤ) (hf : Monotone f) (d : ℕ)
    (s : Finset ℕ) (he : s.card = d+1) (hgap : f d < f (d+1))
    (hne : s ≠ range (d+1)) :
    (∑ i ∈ range (d+1), f i) < ∑ i ∈ s, f i := by
  have hpos : 0 < (range (d+1) \ s).card := by
    by_contra! hh
    have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hh))
    exact hne (eq_of_subset_of_card_le hsub (by rw [he, card_range])).symm
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (Int.natCast_pos.mpr hpos)
    (sub_pos.mpr hgap)) (prefix_gap f hf d s he))

variable {R : Type*} [CommRing R]

/-- All summands are zero in the residue field except possibly
    the initial segment. The exceptional term survives exactly at contact. -/
theorem contact_coefficient (f : ℕ → ℤ) (hf : Monotone f) (d n : ℕ)
    (hd : d+1 ≤ n) (v : Finset ℕ → R) (h : ℤ)
    (hmin : h ≤ ∑ i ∈ range (d+1), f i)
    (hbreak : h = ∑ i ∈ range (d+1), f i → f d < f (d+1))
    (hv : ∀ s ∈ powersetCard (d+1) (range n), v s ≠ 0 ↔ h = ∑ i ∈ s, f i) :
    (∑ s ∈ powersetCard (d+1) (range n), v s) ≠ 0 ↔ h = ∑ i ∈ range (d+1), f i := by
  have hmem : range (d+1) ∈ powersetCard (d+1) (range n) :=
    mem_powersetCard.mpr ⟨range_mono hd, card_range _⟩
  rw [sum_eq_single_of_mem _ hmem, hv _ hmem]
  intro s hs hne
  by_contra h₀
  have he := (mem_powersetCard.mp hs).2
  have e := (hv s hs).mp h₀
  have h' := prefix_minimum f hf d s he
  have eq : h = ∑ i ∈ range (d+1), f i := by omega
  have := prefix_unique f hf d s he (hbreak eq) hne
  omega

end QV.Junction
