import FlagRise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! Support and volume on the lower strand of the local calculation.
For a lower block with identity diagonal, membership in upper-unipotent
times integral implies integrality. We use the bottom block row. -/
noncomputable section
open Matrix Finset
namespace QV.Flags

theorem dominant_zero {I : Type*} [Fintype I] [LinearOrder I] (w : I → ℤ)
    (h : Antitone w) (l : I) (hl : ∀ i, i ≤ l) (he : w l = 0)
    (hd : ∑ i, w i = 0) : ∀ i, w i = 0 := by
  have hn : ∀ i, 0 ≤ w i := fun i => he ▸ h (hl i)
  intro i
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hd i (mem_univ i)

variable {F I J : Type*} [Field F] [Fintype I] [DecidableEq I]

theorem lower_integral (O : Subring F) (i : I → ℕ) (A : Matrix I I F)
    (Z : Matrix I J F) (ha : raises i i A)
    (hA : ∀ a b, (1 + A) a b ∈ O)
    (hZ : ∀ a b, ((1 + A) * Z : Matrix I J F) a b ∈ O) :
    ∀ a b, Z a b ∈ O := by
  refine grade_induction i (fun a => ∀ b, Z a b ∈ O) ?_
  intro a ih b
  have hh : (A * Z : Matrix I J F) a b ∈ O := by
    rw [Matrix.mul_apply]
    apply O.sum_mem
    intro c _
    rcases le_or_gt (i c) (i a) with hc|hc
    · rw [ha a c hc,zero_mul]
      exact O.zero_mem
    · have hn : a ≠ c := by intro he; rw [he] at hc; exact lt_irrefl _ hc
      have hac := hA a c
      rw [Matrix.add_apply, Matrix.one_apply_ne hn,zero_add] at hac
      exact O.mul_mem hac (ih c hc b)
  have hz := O.sub_mem (hZ a b) hh
  rwa [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, add_sub_cancel_right] at hz

variable [Fintype J] [DecidableEq J]

theorem lower_block_integral (O : Subring F) (i : I → ℕ) (A : Matrix I I F)
    (B : Matrix J J F) (Y : Matrix J I F) (Z : Matrix I J F) (ha : raises i i A)
    (hk : ∀ a b, (fromBlocks B Y 0 (1 + A) * fromBlocks 1 0 Z 1 : Matrix (J ⊕ I) (J ⊕ I) F) a b ∈ O) :
    ∀ a b, Z a b ∈ O := by
  apply lower_integral O i A Z ha
  · intro a b
    simpa only [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,zero_add,
      fromBlocks_apply₂₂] using hk (.inr a) (.inr b)
  · intro a b
    simpa only [fromBlocks_multiply,Matrix.mul_one,zero_add,
      fromBlocks_apply₂₁] using hk (.inr a) (.inl b)

theorem column_cost (j : ℕ) :
    (∑ i ∈ range j, (j-i)) = (j+1).choose 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [sum_range_succ', Nat.choose_succ_succ (j+1) 1, Nat.choose_one_right, add_comm (j+1)]
    simp only [Nat.succ_sub_succ, Nat.sub_zero,ih]

theorem lower_cost (r : ℕ) :
    (∑ j ∈ range r, ∑ i ∈ range j, (j-i)) = (r+1).choose 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [sum_range_succ, ih, column_cost, Nat.choose_succ_succ (r+1) 2,add_comm]

theorem lower_volume (q d r : ℕ) :
    (∏ j ∈ range r, ∏ i ∈ range j, q ^ (d * (j-i))) =
      q ^ (d * (r+1).choose 3) := by
  rw [← lower_cost]
  simp_rw [Finset.mul_sum,Finset.prod_pow_eq_pow_sum]

end QV.Flags
