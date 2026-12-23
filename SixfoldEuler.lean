import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

noncomputable section
namespace QV.Sixfold

open Finset

/-- Coefficients of the exponential of a local logarithm via the
Newton recursion. A possible zero of the product on the real line cannot be
ruled out by applying Landau directly to the logarithmic derivative. -/
theorem euler_lower (h p : ℕ → ℝ) (hz : h 0 = 1) (hp : ∀ j, 1 ≤ p (j+1))
    (hn : ∀ n : ℕ, ((n : ℝ)+1) * h (n+1) = ∑ j ∈ range (n+1), h j * p (n-j+1)) :
    ∀ n, 1 ≤ h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact le_of_eq hz.symm
    | succ n =>
      have hs : ((n : ℝ)+1) ≤ ∑ j ∈ range (n+1), h j * p (n-j+1) := by
        calc
          _ = ∑ _ ∈ range (n+1), (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun j hj =>
            one_le_mul_of_one_le_of_one_le (ih j (mem_range.mp hj)) (hp (n-j))
      rw [← hn n] at hs
      exact le_of_mul_le_mul_left (by simpa using hs :
        ((n : ℝ)+1) * 1 ≤ ((n : ℝ)+1) * h (n+1)) (by positivity)

theorem euler_product {ι : Type*} (s : Finset ι) (h : ι → ℕ → ℝ)
    (k : ι → ℕ) (hh : ∀ i n, 1 ≤ h i n) :
    1 ≤ ∏ i ∈ s, h i (k i) := by
  exact one_le_prod₀ (fun i _ => hh i (k i))

end QV.Sixfold
