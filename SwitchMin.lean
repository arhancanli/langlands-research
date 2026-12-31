import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Switch

open Finset

/-- Cumulative sum of the first a and b labelled jumps in two blocks. -/
def cost (f g : ℕ → ℚ) (a b : ℕ) : ℚ :=
  ∑ i ∈ range a, f i + ∑ i ∈ range b, g i

theorem cost_zero (f g : ℕ → ℚ) : cost f g 0 0 = 0 := by simp [cost]

theorem cost_swap (f g : ℕ → ℚ) (a b : ℕ) : cost g f b a = cost f g a b :=
  add_comm _ _

theorem cost_exchange (f g : ℕ → ℚ) (a b : ℕ) (h : f a < g b) :
    cost f g (a+1) b < cost f g a (b+1) := by
  simp only [cost, sum_range_succ]
  linarith

/-- For fixed total rank, adding jumps to the uniformly cheaper block
strictly decreases the cost, including across the middle rank. -/
theorem cost_more {f g : ℕ → ℚ} {n : ℕ}
    (gap : ∀ i < n, ∀ j < n, f i < g j)
    {a b c d : ℕ} (hb : b ≤ n) (hc : c ≤ n) (ht : a+b = c+d)
    (ha : a < c) : cost f g c d < cost f g a b := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    have hstep := cost_exchange f g a b (gap a (by omega) b (by omega))
    rcases Nat.eq_or_lt_of_le (show a+1 ≤ c by omega) with he|he
    · have hbe : b = d := by omega
      rw [← he, ← hbe]
      exact hstep
    exact (ih (a := a+1) (by omega) (by omega) he).trans hstep

theorem cost_min_first {f g : ℕ → ℚ} {n : ℕ}
    (gap : ∀ i < n, ∀ j < n, f i < g j)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    cost f g (min (a+b) n) (a+b-n) ≤ cost f g a b := by
  by_cases h : a < min (a+b) n
  · exact (cost_more gap hb (min_le_right _ _) (by omega) h).le
  have he : min (a+b) n = a := by omega
  have hd : a+b-n = b := by omega
  rw [he, hd]

theorem cost_min_last {f g : ℕ → ℚ} {n : ℕ}
    (gap : ∀ i < n, ∀ j < n, g i < f j)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    cost f g (a+b-n) (min (a+b) n) ≤ cost f g a b := by
  simpa only [Nat.add_comm b a, cost_swap (f := f) (g := g)] using cost_min_first gap hb ha

theorem no_shared_allocation {a b n : ℕ} (hp : 0 < a+b) (hu : a+b < 2*n) :
    a < min (a+b) n ∨ b < min (a+b) n := by omega

end QV.Switch
