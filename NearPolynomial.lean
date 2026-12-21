import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! The residue polynomial from the tame conjugates. -/
noncomputable section
namespace QV.Nearby
open Polynomial Finset

variable {n h : ℕ} {k : Type*} [Field k]

theorem product_field (hn : 0 < n) {x : Fin n → k}
    (hx : Function.Injective x) {a : k} (he : ∀ i, (x i)^n = a) :
    (∏ i, (X - C (x i))) = X^n - C a := by
  let P := ∏ i, (X - C (x i))
  let Q := X^n - C a
  have hm : P.Monic := monic_prod_X_sub_C x _
  have hm' : Q.Monic := monic_X_pow_sub_C a hn.ne'
  have hp : P.natDegree = n := by
    simp [P,natDegree_finsetProd_X_sub_C_eq_card]
  have hq : Q.natDegree = n := natDegree_X_pow_sub_C
  have hdeg : (P-Q).natDegree < n := by
    have hub := natDegree_sub_le P Q
    rw [hp,hq,max_self] at hub
    by_contra! hh
    have heq := Nat.le_antisymm hub hh
    have hz : P-Q=0 := by
      apply leadingCoeff_eq_zero.mp
      unfold leadingCoeff
      rw [heq,coeff_sub,← hp,hm.coeff_natDegree,hp,← hq,hm'.coeff_natDegree,sub_self]
    rw [hz,natDegree_zero] at hh
    omega
  change P=Q
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx _ (by simpa using hdeg)
  intro i
  simp only [P,Q,eval_sub,eval_prod,eval_pow,eval_X,eval_C,he,sub_self,sub_zero]
  exact prod_eq_zero (mem_univ i) (sub_self _)

theorem omitted_product {x : Fin n → k} (i : Fin n)
    {a : k} (he : ∀ i, (x i)^n = a)
    (hall : (∏ i, (X - C (x i))) = X^n - C a) :
    (∏ j ∈ univ.erase i, (X - C (x j))) =
    ∑ l ∈ range n, X^l * C (x i)^(n-1-l) := by
  apply mul_right_cancel₀ (X_sub_C_ne_zero (x i))
  rw [prod_erase_mul _ (fun j => X - C (x j)) (mem_univ i),hall,
      geom_sum₂_mul, ← map_pow, he]

theorem omitted_coefficient {x : Fin n → k} (i : Fin n)
    {a : k} (he : ∀ i, (x i)^n = a)
    (hall : (∏ i, (X - C (x i))) = X^n - C a) (hh : 0 < h) (hh' : h ≤ n) :
    (∏ j ∈ univ.erase i, (X - C (x j))).coeff (n-h) = (x i)^(h-1) := by
  rw [omitted_product i he hall,finsetSum_coeff]
  simp_rw [← map_pow, coeff_mul_C, coeff_X_pow]
  rw [sum_eq_single_of_mem (n-h) (mem_range.mpr (by omega : n-h<n))]
  · simp [show n-1-(n-h)=h-1 by omega]
  · intro l _ hl
    simp [Ne.symm hl]

def firstChange {R : Type*} [CommRing R] (x y : Fin n → R) : R[X] :=
  ∑ i, C (y i) * ∏ j ∈ univ.erase i, (X-C (x j))

theorem first_change_coeff (hn : 0 < n) {x : Fin n → k}
    (hx : Function.Injective x) {a : k} (he : ∀ i, (x i)^n = a)
    (y : Fin n → k) (hh : 0 < h) (hh' : h ≤ n) :
    (firstChange x y).coeff (n-h) = ∑ i, y i * (x i)^(h-1) := by
  rw [firstChange,finsetSum_coeff]
  exact sum_congr rfl fun i _ => by
    rw [coeff_C_mul, omitted_coefficient i he (product_field hn hx he) hh hh']

end QV.Nearby
