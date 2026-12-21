import Cluster
import Mathlib.Algebra.BigOperators.Intervals

/-! Telescoping products with a changing background coefficient. -/
noncomputable section
open Finset

namespace QV.Orbit

theorem transport {b u v : ℕ → ℂ} (hc : ∀ j, b j * v j = b (j+1) * u j) (n : ℕ) :
    b 0 * ∏ i ∈ range n, v i =
      b n + ∑ i ∈ range n, b (i+1) * (u i-1) * ∏ k ∈ Ico (i+1) n, v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih, add_mul, hc, sum_range_succ, sum_mul]
    have he : (∑ i ∈ range n, b (i+1) * (u i-1) * ∏ k ∈ Ico (i+1) (n+1), v k) =
        ∑ i ∈ range n, (b (i+1) * (u i-1) * ∏ k ∈ Ico (i+1) n, v k) * v n := by
      refine sum_congr rfl fun i hi => ?_
      rw [prod_Ico_succ_top (mem_range.mp hi)]
      simp only [mul_assoc]
    rw [he]
    simp only [Ico_self, prod_empty]
    ring

def remainderPair (b u v : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range j, b (i+1) * (u i - 1) * (v j - 1) * ∏ k ∈ Ico (i+1) j, v k

theorem expansion {b u v : ℕ → ℂ} (hc : ∀ j, b j * v j = b (j+1) * u j) (n : ℕ) :
    b 0 * ∏ i ∈ range n, v i = b 0 + (∑ j ∈ range n, b j * (v j - 1)) +
      ∑ j ∈ range n, remainderPair b u v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, sum_range_succ, sum_range_succ]
    have he : remainderPair b u v n =
        (∑ i ∈ range n, b (i+1) * (u i-1) * ∏ k ∈ Ico (i+1) n, v k) * (v n - 1) := by
      unfold remainderPair
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    have ht := transport hc n
    rw [he, eq_sub_iff_add_eq'.mpr ht.symm]
    linear_combination ih

theorem move_cut {b u v : ℕ → ℂ} (hc : ∀ j, b j * v j = b (j+1) * u j) (m : ℕ) :
    b 0 + ∑ j ∈ range m, b j * (v j - 1) =
      b m + ∑ j ∈ range m, b (j+1) * (u j - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, ih, sum_range_succ]
    linear_combination hc m

theorem split_expansion {b u v : ℕ → ℂ} (hc : ∀ j, b j * v j = b (j+1) * u j)
    {m n : ℕ} (hm : m ≤ n) :
    b 0 * ∏ i ∈ range n, v i = b m + (∑ i ∈ range m, b (i+1) * (u i-1)) +
      (∑ i ∈ Ico m n, b i * (v i - 1)) + ∑ j ∈ range n, remainderPair b u v j := by
  rw [expansion hc, ← move_cut hc, ← sum_range_add_sum_Ico (fun j => b j * (v j - 1)) hm, ← add_assoc]

theorem pair_bound {b u v : ℕ → ℂ} (hv : ∀ i, ‖v i‖ = 1) (j : ℕ) :
    ‖remainderPair b u v j - (if 0 < j then b j * (u (j-1) - 1) * (v j - 1) else 0)‖ ≤
      ∑ i ∈ range (j-1), ‖b (i+1)‖ * ‖u i-1‖ * ‖v j-1‖ := by
  cases j with
  | zero => simp [remainderPair]
  | succ j =>
    simp only [remainderPair, Nat.zero_lt_succ, ite_true, Nat.succ_sub_one,
      sum_range_succ (n := j), Ico_self, prod_empty, mul_one, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ?_
    exact sum_le_sum fun i hi => by simp [norm_prod, hv]

end QV.Orbit
