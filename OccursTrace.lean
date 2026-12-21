import Mathlib.Algebra.Polynomial.BigOperators

/-! A trace power transverse to an Eisenstein family, without any hypothesis
on the ordinary trace or distinctness of the eigenvalues. -/
namespace QV.Occurs
open Finset Polynomial
variable {k ι : Type*} [Field k] [CharZero k]

theorem some_nonzero_trace (S : Finset ι) (hS : S.Nonempty) (x : ι → k)
    (hx : ∀ i ∈ S, x i ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ S.card ∧ (∑ i ∈ S, x i ^ j) ≠ 0 := by
  let P : k[X] := ∏ i ∈ S, (X - C (x i))
  have hdeg : P.natDegree ≤ S.card := by
    refine (natDegree_prod_le S (fun i => X - C (x i))).trans ?_
    simp
  have hzero : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold P
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp [hx i hi]
  have hsum : (∑ i ∈ S, P.eval (x i)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  by_contra! h
  simp_rw [eval_eq_sum_range] at hsum
  rw [Finset.sum_comm, Finset.sum_range_succ'] at hsum
  have h1 : (∑ j ∈ range P.natDegree, ∑ i ∈ S, P.coeff (j+1) * x i ^ (j+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Finset.mul_sum, h (j+1) (Nat.succ_pos j) ((mem_range.mp hj).trans_le hdeg), mul_zero]
  rw [h1, zero_add] at hsum
  have hn : (S.card : k) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  apply mul_ne_zero hn hzero
  simpa [nsmul_eq_mul] using hsum

theorem trace_coefficient (S : Finset ι) (hS : S.Nonempty) (x : ι → k)
    (hx : ∀ i ∈ S, x i ≠ 0) (c : k) (hc : c ≠ 0) (a b : k)
    (hab : ∀ j : ℕ, 0 < j → j ≤ S.card → a ^ j ≠ b ^ j) :
    ∃ j : ℕ, 0 < j ∧ j ≤ S.card ∧
       j * c * (a ^ j - b ^ j) * (∑ i ∈ S, x i ^ j) ≠ 0 := by
  obtain ⟨j,hj,hj',ht⟩ := some_nonzero_trace S hS x hx
  exact ⟨j,hj,hj', mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') hc)
      (sub_ne_zero.mpr (hab j hj hj'))) ht⟩

end QV.Occurs
