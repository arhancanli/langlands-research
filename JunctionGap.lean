import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Basic

noncomputable section
namespace QV.Junction

open Finset

/-- A rank is exposed by a supporting line of strict intermediate slope.
    H and the slope are scaled to take integer values. -/
def Exposes (H : ℕ → ℤ) (d : ℕ) (a : ℤ) : Prop :=
  ∀ j, j ≠ d → H d - a * d < H j - a * j

theorem exposed_of_increments (H : ℕ → ℤ) (d : ℕ) (a : ℤ)
    (hl : ∀ i, i < d → H (i+1) - H i < a)
    (hr : ∀ i, d ≤ i → a < H (i+1) - H i) : Exposes H d a := by
  let L := fun j : ℕ => H j - a*j
  have ls (i) (hi : i < d) : L (i+1) < L i := by
    have := hl i hi
    simp only [L, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega
  have rs (i) (hi : d ≤ i) : L i < L (i+1) := by
    have := hr i hi
    simp only [L, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega
  have left (j) (hj : j < d) : L d < L j := by
    have hb : L d < L (d-1) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ d by omega)] using ls (d-1) (by omega)
    exact Nat.decreasingInduction (motive := fun i _ => L d < L i)
      (fun i hi ih => ih.trans (ls i (by omega))) hb (show j ≤ d-1 by omega)
  have right (j) (hj : d < j) : L d < L j := by
    induction j, hj using Nat.le_induction with
    | base => exact rs d le_rfl
    | succ j hj ih => exact ih.trans (rs j (by omega))
  intro j h
  rcases lt_or_gt_of_ne h with lo|hi
  · exact left j lo
  · exact right j hi

theorem exposed_of_strict (H : ℕ → ℤ) (d : ℕ)
    (h : StrictMono (fun i => H (i+1) - H i)) :
    ∃ a, Exposes (fun i => 2*H i) d a := by
  let a := 2*(H (d+1) - H d)-1
  refine ⟨a, exposed_of_increments _ _ _ ?_ ?_⟩
  · intro i hi
    have e : H (i+1) - H i < H (d+1) - H d := h hi
    dsimp [a]
    omega
  · intro i hi
    have e : H (d+1) - H d ≤ H (i+1) - H i := h.monotone hi
    dsimp [a]
    omega

/-- Every nonconstant selection in the roots-of-unity product has
    strictly higher valuation than the all-d selection. -/
theorem mixed_excess {ι : Type*} [Fintype ι] {H : ℕ → ℤ} {d : ℕ} {a : ℤ}
    (hs : Exposes H d a) (j : ι → ℕ)
    (h : ∑ i, (j i : ℤ) = Fintype.card ι * (d : ℤ)) (hne : ∃ i, j i ≠ d) :
    Fintype.card ι * H d < ∑ i, H (j i) := by
  have g : ∑ _ : ι, (H d - a * d) < ∑ i, (H (j i) - a * j i) := by
    apply sum_lt_sum
    · intro i _
      by_cases he : j i = d
      · simp [he]
      exact (hs _ he).le
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i, mem_univ _, hs _ hi⟩
  rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, h, mul_sub,
    mul_left_comm a] at g
  omega

theorem unique_minimum {ι : Type*} [Fintype ι] {H : ℕ → ℤ} {d : ℕ} {a : ℤ}
    (hs : Exposes H d a) (j : ι → ℕ)
    (h : ∑ i, (j i : ℤ) = Fintype.card ι * (d : ℤ))
    (ht : ∑ i, H (j i) ≤ Fintype.card ι * H d) : ∀ i, j i = d := by
  by_contra! e
  exact not_lt_of_ge ht (mixed_excess hs j h e)

end QV.Junction
