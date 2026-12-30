import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.OrbitClass

open Finset
variable {I A : Type*} [Fintype I]

/-- Intervals at a fixed unitary Weil type and exponent modulo one. -/
def active (l r : I → ℤ) (x : ℤ) : Finset I := by
  classical
  exact univ.filter (fun i => l i ≤ x ∧ x ≤ r i)

theorem mem_active {l r : I → ℤ} {x : ℤ} {i : I} :
    i ∈ active l r x ↔ l i ≤ x ∧ x ≤ r i := by simp [active]

/-- Sums of integer endpoints of narrow strings differ by at most one. -/
theorem comparable_active (l r : I → ℤ)
    (h : ∀ i j, l i + r i ≤ l j + r j + 1) (x y : ℤ) :
    active l r x ⊆ active l r y ∨ active l r y ⊆ active l r x := by
  classical
  by_contra! he
  obtain ⟨i,hi,ni⟩ := not_subset.mp he.1
  obtain ⟨j,hj,nj⟩ := not_subset.mp he.2
  rw [mem_active] at hi ni hj nj
  have a := h i j
  have b := h j i
  omega

/-- The number of segments passing through both grades attains its upper bound. -/
theorem maximal_composite [DecidableEq I] (l r : I → ℤ)
    (h : ∀ i j, l i + r i ≤ l j + r j + 1) (x y : ℤ) :
    (active l r x ∩ active l r y).card =
      min (active l r x).card (active l r y).card := by
  rcases comparable_active l r h x y with u|u
  · rw [inter_eq_left.mpr u, min_eq_left (card_le_card u)]
  · rw [inter_eq_right.mpr u, min_eq_right (card_le_card u)]

/-- No deficiency can move between different grades or different Weil types. -/
theorem score_rigidity [Fintype A] (d high low : A → ℕ)
    (hd : ∀ i, 0 < d i) (h : ∀ i, low i ≤ high i)
    (eq : (∑ i, d i * low i) = ∑ i, d i * high i) : low = high := by
  have hz : ∑ i, (d i * high i - d i * low i) = 0 := by
    rw [sum_tsub_distrib univ (fun i _ => Nat.mul_le_mul_left (d i) (h i)),eq,Nat.sub_self]
  funext i
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ i)
  have m := Nat.le_of_sub_eq_zero e
  exact le_antisymm (h i) (Nat.le_of_mul_le_mul_left m (hd i))

/-- Pair coverage on the ordered pairs i ≤ j. -/
def total (l r : I → ℤ) (x y : ℤ) : ℤ :=
  ∑ i, if l i ≤ x ∧ y ≤ r i then 1 else 0

def amount (l r : I → ℤ) (x y : ℤ) : ℤ :=
  ∑ i, if l i = x ∧ r i = y then 1 else 0

theorem segment_inversion (l r : I → ℤ) (x y : ℤ) :
    amount l r x y = total l r x y - total l r (x-1) y -
      total l r x (y+1) + total l r (x-1) (y+1) := by
  unfold amount total
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem equal_cover_recovery {J : Type*} [Fintype J] (l r : I → ℤ) (b e : J → ℤ)
    (h : ∀ x y, x ≤ y → total l r x y = total b e x y)
    (x y : ℤ) (hxy : x ≤ y) : amount l r x y = amount b e x y := by
  rw [segment_inversion,segment_inversion b e,h x y hxy,h (x-1) y (by omega),
    h x (y+1) (by omega),h (x-1) (y+1) (by omega)]

end QV.OrbitClass
