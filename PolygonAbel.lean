import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Polygon

open Finset

def partialMass (x : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, x i

def price (c x : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, c i * x i

theorem mass_succ (x : ℕ → ℚ) (n : ℕ) :
    partialMass x (n+1) = partialMass x n + x n :=
  sum_range_succ x n

theorem summation_by_parts (x c : ℕ → ℚ) (n : ℕ) :
    price c x n = c n * partialMass x n +
      ∑ i ∈ range n, (c i - c (i+1)) * partialMass x (i+1) := by
  induction n with
  | zero => simp [price, partialMass]
  | succ n ih =>
      have he : price c x (n+1) = price c x n + c n * x n := sum_range_succ _ _
      rw [he, ih, sum_range_succ, mass_succ]
      ring

/-- No nonnegativity hypothesis on prices. A Laurent monomial may
have negative exponents, and its total central term cancels. -/
theorem price_minimum (x y c : ℕ → ℚ) (n : ℕ)
    (order : ∀ i, i+1 < n → c (i+1) ≤ c i)
    (hpref : ∀ j, j ≤ n → partialMass y j ≤ partialMass x j)
    (det : partialMass x n = partialMass y n) :
    price c y n ≤ price c x n := by
  rw [summation_by_parts, summation_by_parts x, det]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  have h : i+1 ≤ n := mem_range.mp hi
  obtain lt|eq := h.lt_or_eq
  · exact mul_le_mul_of_nonneg_left (hpref _ h) (sub_nonneg.mpr (order i lt))
  · rw [eq, det]

def vertex (H : ℕ → ℚ) (D : ℕ → ℕ) (i : ℕ) := H (D (i+1)) - H (D i)

theorem prefix_vertex (H : ℕ → ℚ) (D : ℕ → ℕ)
    (h : H (D 0) = 0) (n : ℕ) :
    partialMass (vertex H D) n = H (D n) := by
  unfold partialMass vertex
  rw [sum_range_sub (fun i => H (D i)), h, sub_zero]

theorem laurent_minimum (H : ℕ → ℚ) (D : ℕ → ℕ)
    (x c : ℕ → ℚ) (n : ℕ)
    (hz : H (D 0) = 0)
    (order : ∀ i, i+1 < n → c (i+1) ≤ c i)
    (low : ∀ j, j ≤ n → H (D j) ≤ partialMass x j)
    (det : partialMass x n = H (D n)) :
    price c (vertex H D) n ≤ price c x n := by
  apply price_minimum x _ c n order
  · intro j hj
    rw [prefix_vertex H D hz]
    exact low j hj
  · rw [prefix_vertex H D hz, det]

theorem propagate_bound (H : ℕ → ℚ) (D : ℕ → ℕ)
    (x c : ℕ → ℚ) (n : ℕ) (a L : ℚ)
    (hz : H (D 0) = 0)
    (order : ∀ i, i+1 < n → c (i+1) ≤ c i)
    (low : ∀ j, j ≤ n → H (D j) ≤ partialMass x j)
    (det : partialMass x n = H (D n))
    (hv : L ≤ a + price c (vertex H D) n) :
    L ≤ a + price c x n :=
  hv.trans (add_le_add le_rfl (laurent_minimum H D x c n hz order low det))

end QV.Polygon
