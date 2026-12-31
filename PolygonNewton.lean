import PolygonAbel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Polygon

open Finset

/-- At a strict Hodge jump a negative minimum of the Newton minus
Hodge gap would necessarily be a Newton break. -/
theorem negative_minimum_break (u v x y : ℚ)
    (rise : u < v) (left : x - u ≤ 0) (right : 0 ≤ y - v) : x < y := by
  exact (sub_nonpos.mp left).trans_lt (rise.trans_le (sub_nonneg.mp right))

theorem polygon_at_every_rank (h x : ℕ → ℚ) (n : ℕ)
    (rise : ∀ i, i+1 < n → h i < h (i+1))
    (breaks : ∀ i, i+1 < n → x i < x (i+1) →
         partialMass h (i+1) ≤ partialMass x (i+1))
    (total : partialMass x n = partialMass h n) :
    ∀ j, j ≤ n → partialMass h j ≤ partialMass x j := by
  let gap := fun i => partialMass x i - partialMass h i
  obtain ⟨m,hm,minimum⟩ := exists_min_image (range (n+1)) gap
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have low (j : ℕ) (hj : j ≤ n) : gap m ≤ gap j :=
    minimum j (mem_range.mpr (Nat.lt_succ_of_le hj))
  suffices good : 0 ≤ gap m by
    intro j hj
    exact sub_nonneg.mp (good.trans (low j hj))
  have bound : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
  by_cases he : m = n
  · simp [gap, he, total]
  cases m with
  | zero => simp [gap, partialMass]
  | succ i =>
    have hi : i+1 < n := lt_of_le_of_ne bound he
    have hl := low i (by omega)
    have hr := low (i+1+1) hi
    have hx : x i < x (i+1) := by
      apply negative_minimum_break _ _ _ _ (rise i hi)
      · dsimp [gap] at hl
        rw [mass_succ, mass_succ] at hl
        linarith
      · dsimp [gap] at hr
        rw [mass_succ x (i+1), mass_succ h (i+1)] at hr
        linarith
    exact sub_nonneg.mpr (breaks i hi hx)

theorem smallest_sublist (x : ℕ → ℚ) (inc : Monotone x) (s : Finset ℕ) :
    partialMass x s.card ≤ ∑ i ∈ s, x i := by
  induction s using Finset.induction_on_max with
  | empty => simp [partialMass]
  | insert a s high ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (high a h)
    have sub : s ⊆ range a := fun i hi => mem_range.mpr (high i hi)
    have card : s.card ≤ a := (card_le_card sub).trans (le_of_eq (card_range _))
    rw [card_insert_of_notMem ha, mass_succ, sum_insert ha, add_comm (x a)]
    exact add_le_add ih (inc card)

theorem slope_subset (h x : ℕ → ℚ) (n : ℕ) (inc : Monotone x)
    (rise : ∀ i, i+1 < n → h i < h (i+1))
    (breaks : ∀ i, i+1 < n → x i < x (i+1) →
         partialMass h (i+1) ≤ partialMass x (i+1))
    (total : partialMass x n = partialMass h n)
    (s : Finset ℕ) (hs : s ⊆ range n) :
    partialMass h s.card ≤ ∑ i ∈ s, x i := by
  have hcard : s.card ≤ n := (card_le_card hs).trans (le_of_eq (card_range _))
  exact (polygon_at_every_rank h x n rise breaks total _ hcard).trans
    (smallest_sublist x inc s)

end QV.Polygon
