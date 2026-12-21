import NearPolynomial

/-!
Separation of the trace pairing by simple poles. Works over the splitting
field, so the sample points need not all be defined over the ground field.
-/
noncomputable section
namespace QV.PrimeTest
open Polynomial Finset QV.Nearby

variable {k : Type*} [Field k] {n : ℕ}

theorem change_degree (x y : Fin n → k) :
    (firstChange x y).natDegree ≤ n-1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]

theorem change_value (x : Fin n → k)
    (y : Fin n → k) (i : Fin n) :
    (firstChange x y).eval (x i) = y i * ∏ j ∈ univ.erase i, (x i - x j) := by
  simp only [firstChange,eval_finsetSum,eval_mul,eval_prod,eval_sub,eval_X,eval_C]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  intro j _ hji
  rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (sub_self _),mul_zero]

theorem change_nonzero {x : Fin n → k} (hx : Function.Injective x)
    (y : Fin n → k) (i : Fin n) (hy : y i ≠ 0) : firstChange x y ≠ 0 := by
  intro h
  have he := change_value x y i
  rw [h, eval_zero] at he
  refine (mul_ne_zero hy (prod_ne_zero_iff.mpr ?_)) he.symm
  intro j hj
  exact sub_ne_zero.mpr (fun eq => (mem_erase.mp hj).1 (hx eq.symm))

theorem common_denominator (x y : Fin n → k) (u : k) (hu : ∀ j, u ≠ x j) :
    (firstChange x y).eval u = (∑ i, y i / (u - x i)) * ∏ j, (u - x j) := by
  simp only [firstChange,eval_finsetSum,eval_mul,eval_prod,eval_sub,eval_X,eval_C,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (fun j => u-x j) (mem_univ i), ← mul_assoc,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hu i))]

theorem separate_poles {x : Fin n → k} (hx : Function.Injective x)
    (y : Fin n → k) (i : Fin n) (hy : y i ≠ 0)
    {u : Fin n → k} (hu : Function.Injective u) (hs : ∀ l j, u l ≠ x j) :
    ∃ l, ∑ j, y j / (u l-x j) ≠ 0 := by
  by_contra! h
  apply change_nonzero hx y i hy
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu
  · intro j
    rw [common_denominator x y _ (hs j),h j,zero_mul]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (change_degree x y) (by have := i.isLt; omega)

end QV.PrimeTest
