import PolygonAbel

noncomputable section
namespace QV.Polygon

open Finset

theorem consecutive (h : ℕ → ℚ) (a d : ℕ) :
    partialMass h (a+d) - partialMass h a = ∑ j ∈ range d, h (a+j) := by
  unfold partialMass
  rw [sum_range_add, add_sub_cancel_left]

theorem later_block (h : ℕ → ℚ) (inc : Monotone h)
    (a b d : ℕ) (hab : a ≤ b) :
    partialMass h (a+d) - partialMass h a ≤ partialMass h (b+d) - partialMass h b := by
  rw [consecutive, consecutive]
  exact sum_le_sum fun j _ => inc (Nat.add_le_add_right hab j)

/-- A choice of some of the successive blocks of an increasing list
has mass at least that of the initial interval of the same length. -/
theorem blocks_feasible (h : ℕ → ℚ) (inc : Monotone h)
    (d : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) :
    partialMass h (∑ i ∈ range n, if i ∈ s then d i else 0) ≤
      ∑ i ∈ range n, if i ∈ s then
        vertex (partialMass h) (fun j => ∑ k ∈ range j, d k) i else 0 := by
  induction n with
  | zero => simp [partialMass]
  | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      by_cases hn : n ∈ s
      · simp only [hn, ↓reduceIte]
        have hl : (∑ i ∈ range n, if i ∈ s then d i else 0) ≤ ∑ i ∈ range n, d i := by
          refine sum_le_sum fun i _ => ?_
          split <;> simp
        have he := later_block h inc _ _ (d n) hl
        dsimp only [vertex]
        rw [sum_range_succ d n]
        exact (sub_le_iff_le_add'.mp he).trans (add_le_add ih le_rfl)
      · simp only [hn, ↓reduceIte, add_zero]
        exact ih

theorem total_vertex (h : ℕ → ℚ) (d : ℕ → ℕ) (n : ℕ) :
    partialMass (vertex (partialMass h) (fun j => ∑ i ∈ range j, d i)) n =
      partialMass h (∑ i ∈ range n, d i) :=
  prefix_vertex (partialMass h) _ (by simp [partialMass]) n

end QV.Polygon
