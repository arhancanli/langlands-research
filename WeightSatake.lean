import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.Weights

open Finset
variable {n : ℕ}

def toll (q : ℤ) (w : Equiv.Perm (Fin n)) (i j : Fin n) :=
  if i < j ∧ w j < w i then q else 0

def crossing (b : Fin n → ℤ) (w : Equiv.Perm (Fin n)) (i j : Fin n) :=
  (if w i < w j then b (w j) else 0) - (if i < j then b (w j) else 0)

theorem crossing_sum (b : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    ∑ j, ∑ i, crossing b w i j =
      (∑ j, (j.val : ℤ) * b j) - (∑ j, (j.val : ℤ) * b (w j)) := by
  have card (a : Fin n) (d : ℤ) :
      (∑ i, if i < a then d else 0) = (a.val : ℤ) * d := by
    rw [← sum_filter, show univ.filter (· < a) = Iio a by ext; simp]
    simp [Fin.card_Iio]
  have each (j : Fin n) : (∑ i, crossing b w i j) =
      ((w j).val : ℤ) * b (w j) - (j.val : ℤ) * b (w j) := by
    unfold crossing
    rw [sum_sub_distrib, Equiv.sum_comp w (fun i => if i < w j then b (w j) else 0),
      card, card]
  simp_rw [each]
  rw [sum_sub_distrib, Equiv.sum_comp w (fun j => (j.val : ℤ) * b j)]

theorem inversion_bound {b : Fin n → ℤ} {q : ℤ}
    (hb : ∀ i j, i < j → q ≤ b j - b i) (w : Equiv.Perm (Fin n)) :
    (∑ j, ∑ i, toll q w i j) ≤
      (∑ j, (j.val : ℤ) * b j) - (∑ j, (j.val : ℤ) * b (w j)) := by
  rw [← crossing_sum]
  have one (i j : Fin n) : toll q w i j + toll q w j i ≤
      crossing b w i j + crossing b w j i := by
    have inj := w.injective.eq_iff (a := i) (b := j)
    have h₁ := hb (w i) (w j)
    have h₂ := hb (w j) (w i)
    unfold toll crossing
    split_ifs <;> omega
  have hh := sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun i _ => one i j))
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := toll q w), sum_comm (f := crossing b w)] at hh
  omega

theorem inversion_positive {q : ℤ} (hq : 0 < q)
    (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) : 0 < ∑ j, ∑ i, toll q w i j := by
  have h : ∃ i j, i < j ∧ w j < w i := by
    by_contra! h
    have hs : StrictMono w := fun i j hij =>
      lt_of_le_of_ne (h i j hij) (w.injective.ne hij.ne)
    exact hw (Equiv.ext (congrFun hs.eq_id))
  obtain ⟨i, j, hij⟩ := h
  have hnn (i j : Fin n) : 0 ≤ toll q w i j := by unfold toll; split <;> omega
  exact sum_pos' (fun j _ ↦ sum_nonneg fun i _ ↦ hnn i j)
    ⟨j, mem_univ _, sum_pos' (fun i _ ↦ hnn i j) ⟨i, mem_univ _, by simp [toll, hij, hq]⟩⟩

/-- A regular coweight with gaps at least two pays at least twice
    the worst possible denominator loss in the Weyl summand. -/
theorem permutation_cost {a b : Fin n → ℤ} {q : ℤ} (hq : 0 < q)
    (ha : Antitone (fun i => a i + 2 * (i.val : ℤ)))
    (hb : ∀ i j, i < j → q ≤ b j - b i) (w : Equiv.Perm (Fin n)) :
    2 * (∑ j, ∑ i, toll q w i j) ≤
      (∑ j, a j * b (w j)) - (∑ j, a j * b j) := by
  have hbm : StrictMono b := by
    intro i j hij
    have := hb i j hij
    omega
  have ht := (ha.antivary hbm.monotone).sum_mul_le_sum_mul_comp_perm (σ := w)
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at ht
  have := inversion_bound hb w
  omega

theorem positive_excess {a b : Fin n → ℤ} {q : ℤ} (hq : 0 < q)
    (ha : Antitone (fun i => a i + 2 * (i.val : ℤ)))
    (hb : ∀ i j, i < j → q ≤ b j - b i) (w : Equiv.Perm (Fin n))
    (hw : w ≠ 1) {loss : ℤ} (hl : loss ≤ ∑ j, ∑ i, toll q w i j) :
    0 < (∑ j, a j * b (w j)) - (∑ j, a j * b j) - loss := by
  have := inversion_positive hq w hw
  have := permutation_cost hq ha hb w
  omega

end QV.Weights
