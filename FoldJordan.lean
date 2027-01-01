import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

noncomputable section
namespace QV.Equalize

open Finset

variable {ι : Type*}

/-- Contribution to the rank of the k-th power from a multiset of blocks. -/
def rankAt (I : Finset ι) (len : ι → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ I, (len i - k)

theorem count_lengths (I : Finset ι) (len : ι → ℕ) (k : ℕ) :
    rankAt I len k + rankAt I len (k+2) =
      (I.filter (fun i => len i = k+1)).card + 2 * rankAt I len (k+1) := by
  unfold rankAt
  have b : (I.filter (fun i => len i = k+1)).card =
      ∑ i ∈ I, (if len i = k+1 then 1 else 0 : ℕ) := by simp [sum_boole]
  rw [← sum_add_distrib, b, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  split <;> omega

theorem same_segments {κ : Type*} (I : Finset ι) (J : Finset κ)
    (len : ι → ℕ) (len' : κ → ℕ)
    (specializes : ∀ k, rankAt I len k ≤ rankAt J len' k)
    (generic : ∀ k, rankAt J len' k ≤ rankAt I len k) (k : ℕ) :
    (I.filter (fun i => len i = k+1)).card =
      (J.filter (fun i => len' i = k+1)).card := by
  have eq : ∀ t, rankAt I len t = rankAt J len' t :=
    fun t => le_antisymm (specializes t) (generic t)
  have a := count_lengths I len k
  simp only [eq] at a
  exact Nat.add_right_cancel (a.symm.trans (count_lengths J len' k))

theorem composite_bound {α : Type*} (s : Finset α) (levels : α → Finset ι)
    (t : Finset ι) (covered : ∀ j ∈ s, t ⊆ levels j) :
    ∀ j ∈ s, t.card ≤ (levels j).card :=
  fun j hj => card_le_card (covered j hj)

theorem attain_minimum {α : Type*} (s : Finset α) (levels : α → Finset ι)
    (t : Finset ι) (j : α) (hj : j ∈ s)
    (covered : ∀ k ∈ s, t ⊆ levels k)
    (layers : ∀ k ∈ s, levels j ⊆ levels k)
    (full : ∀ i ∈ levels j, (∀ k ∈ s, i ∈ levels k) → i ∈ t) :
    t.card = (levels j).card := by
  apply le_antisymm (composite_bound s levels t covered j hj)
  apply card_le_card
  intro i hi
  exact full i hi (fun k hk => layers k hk hi)

end QV.Equalize
