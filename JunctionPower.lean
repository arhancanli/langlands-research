import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace QV.Junction

open Finset

def staircase (d : ℕ) := ∑ i ∈ range d, i

theorem rank_sum (s : Finset ℕ) :
    staircase s.card ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp [staircase]
  | insert a s h ih =>
    have ha : a ∉ s := fun hx => lt_irrefl a (h a hx)
    have hc : s.card ≤ a := by
      simpa using card_le_card (show s ⊆ range a from fun i hi => mem_range.mpr (h i hi))
    unfold staircase at *
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ]
    omega

theorem rank_sum_eq (s : Finset ℕ) (he : (∑ i ∈ s, i) = staircase s.card) :
    s = range s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hx => lt_irrefl a (h a hx)
    have hc : s.card ≤ a := by
      simpa using card_le_card (show s ⊆ range a from fun i hi => mem_range.mpr (h i hi))
    have hb := rank_sum s
    unfold staircase at he hb
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ] at he
    have hs := ih (by unfold staircase; omega)
    rw [card_insert_of_notMem ha, range_add_one, show a = s.card by omega]
    exact congrArg (insert s.card) hs

theorem reflected_sum {s : Finset ℕ} {l : ℕ} (hs : s ⊆ range l) :
    staircase s.card ≤ ∑ i ∈ s, (l-1-i) := by
  have h : Set.InjOn (fun i => l-1-i) (↑s : Set ℕ) := by
    intro i hi j hj he
    have := mem_range.mp (hs hi)
    have := mem_range.mp (hs hj)
    dsimp at he
    omega
  have h' := rank_sum (s.image fun i => l-1-i)
  rwa [card_image_of_injOn h, sum_image h] at h'

theorem reflected_range (l d : ℕ) (h : d ≤ l) :
    (∑ i ∈ range d, (l-1-i)) = staircase d + d*(l-d) := by
  have hsum : (∑ i ∈ range d, (l-1-i)) + staircase d = d*(l-1) := by
    unfold staircase
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range d, (l-1) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        omega
      _ = _ := by simp
  have hc : d*(l-1) = d*(d-1) + d*(l-d) := by
    by_cases hd : d = 0
    · simp [hd]
    rw [← Nat.mul_add, show d-1+(l-d) = l-1 by omega]
  have ht : staircase d * 2 = d*(d-1) := sum_range_id_mul_two d
  omega

variable {R : Type*} [CommRing R]

def normalizedTerm (x y : R) (l d : ℕ) (s : Finset ℕ) :=
  x ^ ((∑ i ∈ s, (l-1-i)) - staircase d) * y ^ ((∑ i ∈ s, i) - staircase d)

theorem cancel_pair (x y : R) (l d : ℕ) {s : Finset ℕ}
    (hs : s ∈ powersetCard d (range l)) :
    (∏ i ∈ s, (x^(l-1-i) * y^i)) = (x*y)^staircase d * normalizedTerm x y l d s := by
  obtain ⟨h, he⟩ := mem_powersetCard.mp hs
  have hx := reflected_sum h
  have hy := rank_sum s
  rw [he] at hx hy
  unfold normalizedTerm
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    mul_pow, mul_mul_mul_comm (x^staircase d), ← pow_add, ← pow_add, Nat.add_sub_of_le hx, Nat.add_sub_of_le hy]

theorem symmetric_reduction (x : R) (l d : ℕ) (h : d ≤ l) :
    ∑ s ∈ powersetCard d (range l), normalizedTerm x 0 l d s = x^(d*(l-d)) := by
  rw [sum_eq_single (range d)]
  · simp [normalizedTerm, reflected_range l d h, show (∑ i ∈ range d, i) = staircase d from rfl]
  · intro s hs hne
    have he := (mem_powersetCard.mp hs).2
    have hi := rank_sum s
    rw [he] at hi
    have ht : (∑ i ∈ s, i) ≠ staircase d := by
      intro hx
      have := rank_sum_eq s (he.symm ▸ hx)
      exact hne (this.trans (congrArg range he))
    simp [normalizedTerm, zero_pow (show (∑ i ∈ s, i) - staircase d ≠ 0 by omega)]
  · intro he
    exact (he (mem_powersetCard.mpr ⟨range_mono h, card_range _⟩)).elim

theorem block_factorization (x y : R) (l d : ℕ) :
    (∑ s ∈ powersetCard d (range l), ∏ i ∈ s, (x^(l-1-i) * y^i)) =
    (x*y)^staircase d * ∑ s ∈ powersetCard d (range l), normalizedTerm x y l d s := by
  rw [mul_sum]
  exact sum_congr rfl (fun _ h => cancel_pair x y l d h)

theorem block_contact [Nontrivial R] (l d : ℕ) (h : d ≤ l) :
    (∑ s ∈ powersetCard d (range l), normalizedTerm (0 : R) 0 l d s) ≠ 0 ↔
      d = 0 ∨ d = l := by
  rw [symmetric_reduction _ _ _ h]
  by_cases hx : d*(l-d) = 0
  · rw [hx, pow_zero]
    rcases Nat.mul_eq_zero.mp hx with e|e
    · simp [e]
    · simp [show d = l by omega]
  · have hd : d ≠ 0 := by intro e; simp [e] at hx
    have hl : d ≠ l := by intro e; simp [e] at hx
    simp [zero_pow hx, hd, hl]

end QV.Junction
