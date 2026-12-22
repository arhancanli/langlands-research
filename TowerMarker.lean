import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Tower3

/-! On a cyclic fibre of length m every list summing to zero is
a difference list. Translating the whole list preserves comparisons
in that fibre and permits normalization before taking differences. -/

open Finset
variable {K : Type*} [Field K]

theorem centered (m : ℕ) (w : ℕ → K) (hm : (m : K) ≠ 0) :
    ∑ i ∈ range m, (w i - (∑ j ∈ range m, w j)/(m:K)) = 0 := by
  rw [sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hm,sub_self]

theorem partial_solution (m : ℕ) (w : ℕ → K) (hs : ∑ i ∈ range m, w i = 0) :
    ∃ v : ℕ → K, v 0 = v m ∧ ∀ i, v (i+1) - v i = w i := by
  refine ⟨fun i => ∑ j ∈ range i, w j,?_,?_⟩
  · dsimp only
    rw [range_zero,sum_empty,hs]
  · intro i
    dsimp only
    rw [sum_range_succ,add_sub_cancel_left]

theorem translated_solution (m : ℕ) (w : ℕ → K) (hm : (m : K) ≠ 0) :
    ∃ v : ℕ → K, v 0 = v m ∧
      ∀ i j, (v (i+1) - v i) - (v (j+1) - v j) = w i - w j := by
  obtain ⟨v,h0,h⟩ := partial_solution m _ (centered m w hm)
  refine ⟨v,h0,?_⟩
  intro i j
  rw [h i,h j,sub_sub_sub_cancel_right]

theorem two_fibres (A B : Finset K) (x y z : K)
    (first : x-y ∉ A) (second : y-x ∉ B) :
    (x-z)-(y-z) ∉ A ∧ (-(x-z))-(-(y-z)) ∉ B := by
  rw [sub_sub_sub_cancel_right,neg_sub_neg,sub_sub_sub_cancel_right]
  exact ⟨first,second⟩

end QV.Tower3
