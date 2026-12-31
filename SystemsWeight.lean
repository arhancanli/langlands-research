import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace QV.Systems

open Finset

variable {I : Type} [Fintype I] [Nonempty I]

/-- An integer average of numbers in the open unit interval about zero
must vanish. The numbers here are twice the local exponents relative
to the normalization of the ambient representation. -/
theorem weight_bound (e : I → ℝ) (w : ℤ)
    (bounds : ∀ i, -1 < e i ∧ e i < 1)
    (det : ∑ i, e i = (Fintype.card I : ℝ) * w) : w = 0 := by
  have hi := sum_lt_sum (s := univ) (f := e) (g := fun _ => (1 : ℝ))
    (fun i _ => (bounds i).2.le) ⟨Classical.arbitrary I, mem_univ _, (bounds _).2⟩
  have lo := sum_lt_sum (s := univ) (f := fun _ => (-1 : ℝ)) (g := e)
    (fun i _ => (bounds i).1.le) ⟨Classical.arbitrary I, mem_univ _, (bounds _).1⟩
  have card : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [det] at hi lo
  simp at hi lo
  have hp : (w : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_left _ card.le
    simpa only [mul_one] using hi
  have hn : (-1 : ℝ) < w := by
    apply lt_of_mul_lt_mul_left _ card.le
    simpa only [mul_neg_one] using lo
  have hp' : w < 1 := by exact_mod_cast hp
  have hn' : -1 < w := by exact_mod_cast hn
  omega

theorem common_weight (e : I → ℝ) (v w : ℤ)
    (bounds : ∀ i, -1 < e i ∧ e i < 1)
    (det : ∑ i, e i = (Fintype.card I : ℝ) * ((v : ℝ) - (w : ℝ))) : v = w := by
  apply sub_eq_zero.mp
  apply weight_bound e _ bounds
  rw [Int.cast_sub]
  exact det

theorem endpoint_fails (n : ℕ) :
    (∑ _ : Fin n, (1 : ℝ)) = (Fintype.card (Fin n) : ℝ) * ((1 : ℤ) : ℝ) := by
  simp

end QV.Systems
