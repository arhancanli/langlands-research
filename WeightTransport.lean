import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic

noncomputable section
namespace QV.Weights

open Finset
variable {ι : Type*} [Fintype ι]

/-- Degrees run over an even cycle containing the bounded complex with
    zero padding. The kernel in the cone sits one degree earlier. -/
theorem special_euler (next : Equiv.Perm ι) (sign a b c : ι → ℤ)
    (hs : ∀ i, sign (next i) = - sign i)
    (hc : ∀ i, c i = a i + b (next i)) :
    (∑ i, sign i * c i) = ∑ i, sign i * (a i - b i) := by
  have h (i : ι) : sign i * b (next i) = -(sign (next i) * b (next i)) := by
    rw [hs, neg_mul, neg_neg]
  simp_rw [hc, mul_add, h, mul_sub]
  rw [sum_add_distrib, sum_neg_distrib, Equiv.sum_comp next (fun i => sign i * b i),
    sum_sub_distrib, sub_eq_add_neg]

theorem euler_survival (next : Equiv.Perm ι) (sign a b d e c : ι → ℤ)
    (hs : ∀ i, sign (next i) = - sign i)
    (hc : ∀ i, c i = a i + b (next i))
    (hc' : ∀ i, c i = d i + e (next i))
    (hpos : ∀ i, 0 ≤ sign i * (a i - b i))
    (i : ι) (hi : 0 < sign i * (a i - b i)) :
    ∃ j, 0 < sign j * (d j - e j) := by
  have h : 0 < ∑ i, sign i * (a i - b i) :=
    sum_pos' (fun k _ => hpos k) ⟨i, mem_univ _, hi⟩
  rw [← special_euler next sign a b c hs hc, special_euler next sign d e c hs hc'] at h
  by_contra! hh
  exact (not_lt_of_ge (sum_nonpos (fun k _ => hh k))) h

/-- A comparison still detects a horizontal term if all terms on the
    known side are confined to one parity. -/
theorem parity_survival (next : Equiv.Perm ι) (sign a b d e c : ι → ℤ)
    (hs : ∀ i, sign (next i) = - sign i)
    (hc : ∀ i, c i = a i + b (next i))
    (hc' : ∀ i, c i = d i + e (next i))
    (ha : ∀ i, b i ≤ a i) (hd : ∀ i, e i ≤ d i)
    (hp : ∀ i, b i < a i → sign i = 1)
    (i : ι) (hi : b i < a i) :
    ∃ j, e j < d j ∧ 0 < sign j := by
  have hp' (j : ι) : 0 ≤ sign j * (a j - b j) := by
    rcases (ha j).eq_or_lt with he|he
    · rw [he, sub_self, mul_zero]
    · rw [hp j he, one_mul]
      omega
  obtain ⟨j, hj⟩ := euler_survival next sign a b d e c hs hc hc' hp' i
    (by rw [hp i hi, one_mul]; omega)
  refine ⟨j, ?_, ?_⟩
  · rcases (hd j).eq_or_lt with he|he
    · simp [he] at hj
    · exact he
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hd j)))) hj

end QV.Weights
