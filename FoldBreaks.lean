import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Equalize

open Finset

/-- A monotone shift list with opposite endpoints and zero mean
has a definite negative gap at *every* proper nonempty prefix. -/
theorem prefix_gap (b : ℕ → ℚ) (B : ℚ) (N j : ℕ)
    (first : b 0 = -B) (last : b (N-1) = B)
    (inc : ∀ x y, x ≤ y → y < N → b x ≤ b y)
    (total : ∑ i ∈ range N, b i = 0)
    (hj : 0 < j) (h : j < N) :
    ∑ i ∈ range j, b i ≤ -B := by
  by_cases s : b (j-1) ≤ 0
  · have h0 : (0 : ℕ) ∈ range j := mem_range.mpr hj
    have a : ∀ i ∈ range j, 0 ≤ -b i := by
      intro i hi
      have e := mem_range.mp hi
      exact neg_nonneg.mpr ((inc i (j-1) (by omega) (by omega)).trans s)
    have w := single_le_sum a h0
    rw [sum_neg_distrib, first] at w
    exact neg_le_neg_iff.mp w
  · have a : ∀ i ∈ Ico j N, 0 ≤ b i := by
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      exact (not_le.mp s).le.trans (inc (j-1) i (by omega) up)
    have q : N - 1 ∈ Ico j N := mem_Ico.mpr ⟨by omega, by omega⟩
    have w := single_le_sum a q
    rw [last] at w
    have e := sum_range_add_sum_Ico b h.le
    linarith

theorem wide_shift (N j : ℕ) (l u B : ℚ) (lo : l ≤ u)
    (hj : j ≤ N) (gap : (N : ℚ) * (u-l) < B) :
    (j : ℚ) * u - B < (j : ℚ) * l := by
  have a : (j : ℚ) ≤ N := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr lo)]

/-- A single wide, balanced twist works simultaneously at all
ranks. The Newton slopes need not be distinct or integral. -/
theorem contact_free (b h x : ℕ → ℚ) (B l u : ℚ) (N : ℕ)
    (first : b 0 = -B) (last : b (N-1) = B)
    (inc : ∀ i j, i ≤ j → j < N → b i ≤ b j)
    (total : ∑ i ∈ range N, b i = 0)
    (lo : l ≤ u) (gap : (N : ℚ) * (u-l) < B)
    (hh : ∀ i < N, h i ≤ u) (hx : ∀ i < N, l ≤ x i)
    (j : ℕ) (hj : 0 < j) (lt : j < N) :
    ∑ i ∈ range j, (h i + b i) < ∑ i ∈ range j, x i := by
  have a := sum_le_card_nsmul (range j) h u
    (fun i hi => hh i ((mem_range.mp hi).trans lt))
  have c := card_nsmul_le_sum (range j) x l
    (fun i hi => hx i ((mem_range.mp hi).trans lt))
  rw [card_range, nsmul_eq_mul] at a c
  rw [sum_add_distrib]
  have neg := prefix_gap b B N j first last inc total hj lt
  linarith [wide_shift N j l u B lo lt.le gap]

theorem separated_blocks (a a' b b' l u : ℚ)
    (ha : a ≤ u) (ha' : l ≤ a') (sep : u-l < b'-b) :
    a+b < a'+b' := by linarith

end QV.Equalize
