import NearConjugates

/-! First-order expansion of the norm polynomial over a ring modulo
the square of the increment. The residue computation is in NearConjugates. -/
noncomputable section
namespace QV.Nearby
open Polynomial Finset

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

theorem product_linear (s : Finset ι) (x y : ι → R) {d : R} (hd : d^2=0) :
    (∏ i ∈ s, (x i + d*y i)) =
    (∏ i ∈ s, x i) + d*∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,prod_insert hi,sum_insert hi,erase_insert hi]
    have aux :
        ∑ j ∈ s, y j * ∏ u ∈ (insert i s).erase j, x u =
        x i * ∑ j ∈ s, y j * ∏ u ∈ s.erase j, x u := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hij : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne hij.symm,prod_insert (by simp [hi])]
      ring
    rw [aux]
    generalize (∏ j ∈ s, x j) = z
    generalize (∑ j ∈ s, y j * ∏ k ∈ s.erase j, x k) = v
    calc
      _ = x i*z + d*(y i*z+x i*v) + d^2*(y i*v) := by ring
      _ = _ := by rw [hd,zero_mul,add_zero]

theorem change_polynomial {n : ℕ} (x y : Fin n → R) {d : R} (hd : d^2=0) :
    (∏ i, (X - C (x i) + C (d*y i))) - (∏ i, (X - C (x i))) =
    C d * firstChange x y := by
  simp_rw [map_mul]
  rw [product_linear univ (fun i => X-C (x i)) (fun i => C (y i))
    (d:=C d) (by rw [← map_pow,hd,map_zero])]
  exact add_sub_cancel_left _ _

end QV.Nearby
