import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bonferroni polynomials in one block and their lower-bound combination
over arbitrarily many blocks. -/
noncomputable section
open Finset
namespace QV.Sparse

/-- Input b counts failures within one block. -/
def block (b m : ℕ) : ℝ :=
  ((∑ l ∈ range (2*m+1), ((-1)^l * b.choose l : ℤ)) : ℤ)

def pass (b : ℕ) : ℝ := if b = 0 then 1 else 0

theorem block_zero (m : ℕ) : block 0 m = 1 := by
  unfold block
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  simp

theorem block_succ (b m : ℕ) : block (b+1) m = b.choose (2*m) := by
  unfold block
  rw [Int.alternating_sum_range_choose_eq_choose, pow_mul, neg_one_sq, one_pow, one_mul]
  simp

theorem block_bounds (b m : ℕ) :
    pass b ≤ block b m ∧ block b m - pass b ≤ b.choose (2*m) := by
  cases b with
  | zero => simp [pass, block_zero]
  | succ b =>
    rw [block_succ, show pass (b+1) = 0 by simp [pass], sub_zero]
    exact ⟨by positivity, by exact_mod_cast Nat.choose_le_succ b (2*m)⟩

variable {ι : Type*} [DecidableEq ι]

def loss (s : Finset ι) (U E : ι → ℝ) : ℝ :=
  ∑ i ∈ s, E i * ∏ j ∈ s.erase i, U j

theorem loss_insert (U E : ι → ℝ) {s : Finset ι} {a : ι} (ha : a ∉ s) :
    loss (insert a s) U E = E a * ∏ j ∈ s, U j + U a * loss s U E := by
  unfold loss
  rw [sum_insert ha, erase_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hia : i ≠ a := by rintro rfl; exact ha hi
  rw [erase_insert_of_ne hia.symm, prod_insert (by simp [ha])]
  ring

theorem product_difference (I U E : ι → ℝ)
    (hi : ∀ j, 0 ≤ I j) (hu : ∀ j, I j ≤ U j) (he : ∀ j, U j - I j ≤ E j)
    (s : Finset ι) :
    (∏ j ∈ s, U j) - (∏ j ∈ s, I j) ≤ loss s U E := by
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert a s ha ih =>
    have hm : (∏ j ∈ s, I j) ≤ ∏ j ∈ s, U j :=
      prod_le_prod₀ (fun j _ => hi j) (fun j _ => hu j)
    have hE : 0 ≤ E a := (sub_nonneg.mpr (hu a)).trans (he a)
    have h1 := mul_le_mul_of_nonneg_left ih ((hi a).trans (hu a))
    have h2 := mul_le_mul_of_nonneg_right (he a)
      (prod_nonneg (s := s) (fun j _ => hi j))
    have h3 := mul_le_mul_of_nonneg_left hm hE
    rw [loss_insert _ _ ha, prod_insert ha, prod_insert ha]
    linarith

/-- Pointwise truncated inclusion-exclusion, so no probabilistic
independence is needed in the interval being sieved. -/
theorem pointwise_sieve (b m : ι → ℕ) (s : Finset ι) :
    (∏ j ∈ s, block (b j) (m j)) -
      loss s (fun j => block (b j) (m j)) (fun j => (b j).choose (2*m j)) ≤
    ∏ j ∈ s, pass (b j) := by
  rw [sub_le_comm]
  exact product_difference _ _ _ (fun j => by unfold pass; split <;> norm_num)
    (fun j => (block_bounds _ _).1) (fun j => (block_bounds _ _).2) s

/-- For the independent model, comparison to a product lower bound only
uses the sum of relative truncation errors. -/
theorem independent_sieve (s : Finset ι) (p U E r : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hu : ∀ j, p j ≤ U j)
    (he : ∀ j, E j ≤ r j * U j) (hr : (∑ j ∈ s, r j) ≤ 1/2) :
    (∏ j ∈ s, p j)/2 ≤ (∏ j ∈ s, U j) - loss s U E := by
  have hn : ∀ j, 0 ≤ U j := fun j => (hp j).trans (hu j)
  have hl : loss s U E ≤ (∑ j ∈ s, r j) * ∏ j ∈ s, U j := by
    unfold loss
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have h := mul_le_mul_of_nonneg_right (he j)
      (prod_nonneg (s := s.erase j) (fun i _ => hn i))
    rwa [mul_assoc, mul_prod_erase _ U hj] at h
  have hq := hl.trans (mul_le_mul_of_nonneg_right hr (prod_nonneg (fun i _ => hn i)))
  have hm : (∏ j ∈ s, p j) ≤ ∏ j ∈ s, U j :=
    prod_le_prod₀ (fun j _ => hp j) (fun j _ => hu j)
  linarith

/-- A strict average inequality ensures an admissible integer, even with
a signed approximating weight. -/
theorem interval_witness {α : Type*} (s : Finset α) (b : α → ι → ℕ) (m : ι → ℕ)
    (T : Finset ι) {main err : ℝ} (h : err < main)
    (hdisc : main - err ≤ ∑ x ∈ s, ((∏ j ∈ T, block (b x j) (m j)) -
      loss T (fun j => block (b x j) (m j)) (fun j => (b x j).choose (2*m j)))) :
    ∃ x ∈ s, ∀ j ∈ T, b x j = 0 := by
  by_contra! hfail
  have ht : 0 < ∑ x ∈ s, ∏ j ∈ T, pass (b x j) :=
    lt_of_lt_of_le (sub_pos.mpr h) (hdisc.trans (sum_le_sum (fun x _ => pointwise_sieve (b x) m T)))
  have hzero : ∑ x ∈ s, ∏ j ∈ T, pass (b x j) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨j,hj,hb⟩ := hfail x hx
    exact prod_eq_zero hj (by simp [pass, hb])
  exact (ne_of_gt ht) hzero

end QV.Sparse
