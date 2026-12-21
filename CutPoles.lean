import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-! Multiple poles in the upper-depth comparison, after collecting
all contributions with a common pole. -/
noncomputable section
namespace QV.Cut
open Finset Polynomial

variable {K : Type*} [Field K] {M r : ℕ}

def denominator (a : Fin M → K) (r : ℕ) := (∏ i, (X - C (a i)))^r

def numerator (a : Fin M → K) (r : ℕ) (P : Fin M → K[X]) :=
  ∑ i, P i * (∏ j ∈ univ.erase i, (X-C (a j)))^r

def fractions (a : Fin M → K) (r : ℕ) (P : Fin M → K[X]) (x : K) :=
  ∑ i, (P i).eval x / (x-a i)^r

theorem degree_den (a : Fin M → K) :
    (denominator a r).natDegree = r*M := by
  rw [denominator,natDegree_pow,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin]

theorem degree_num (a : Fin M → K) {P : Fin M → K[X]} (hp : ∀ i, (P i).natDegree < r)
    (hm : 0 < M) (hr : 0 < r) :
    (numerator a r P).natDegree < r*M := by
  have h : (numerator a r P).natDegree ≤ r*M-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin,Nat.mul_sub,mul_one]
    have := hp i
    have := Nat.le_mul_of_pos_right r hm
    omega
  have := Nat.mul_pos hr hm
  omega

theorem pole_den (a : Fin M → K) (i : Fin M) (hr : 0 < r) :
    (denominator a r).eval (a i)=0 := by
  simp only [denominator,eval_pow,eval_prod,eval_sub,eval_X,eval_C]
  rw [prod_eq_zero (mem_univ i) (sub_self _), zero_pow hr.ne']

theorem pole_num {a : Fin M → K} (ha : Function.Injective a) (i : Fin M) (hr : 0 < r)
    {P : Fin M → K[X]} (he : (P i).eval (a i) ≠ 0) :
    (numerator a r P).eval (a i) ≠ 0 := by
  simp only [numerator,eval_finsetSum,eval_mul,eval_pow,eval_prod,eval_sub,eval_X,eval_C]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact mul_ne_zero he (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun j hj =>
      sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha h.symm)))))
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm,mem_univ i⟩) (sub_self _),
        zero_pow hr.ne',mul_zero]

theorem clear_poles (a : Fin M → K) (P : Fin M → K[X]) (r : ℕ)
    (x : K) (hx : ∀ j, x ≠ a j) :
    (numerator a r P).eval x = fractions a r P x * (denominator a r).eval x := by
  simp only [numerator,denominator,fractions,eval_finsetSum,eval_mul,eval_pow,eval_prod,
    eval_sub,eval_X,eval_C,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (fun j => x-a j) (mem_univ i),mul_pow,← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (hx i)))]

theorem detect_pole {a : Fin M → K} (ha : Function.Injective a) (i : Fin M) (hr : 0 < r)
    {P : Fin M → K[X]} (hp : ∀ i, (P i).natDegree < r) (he : (P i).eval (a i) ≠ 0)
    {ι : Type*} [Fintype ι] {x : ι → K} (hx : Function.Injective x)
    (hu : ∀ l j, x l ≠ a j) (hc : r*M ≤ Fintype.card ι) :
    ∃ l, fractions a r P (x l) ≠ 0 := by
  by_contra! h
  have hzero : numerator a r P=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro l
      rw [clear_poles _ _ _ _ (hu l),h l,zero_mul]
    · exact lt_of_lt_of_le (degree_num a hp (by have := i.isLt; omega) hr) hc
  apply pole_num ha i hr he
  rw [hzero,eval_zero]

end QV.Cut
