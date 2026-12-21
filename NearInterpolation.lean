import Mathlib.LinearAlgebra.Vandermonde

/-!
Recovery inside any submodule. For the second range in nearby.tex the
scalars are in O_F, the coefficients live in P, and S is a fractional
ideal of P regarded as an O_F-submodule.
-/
namespace QV.Nearby
open Finset Matrix
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U] {n : ℕ}

theorem units_product {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) :=
  prod_induction f IsUnit (fun _ _ hx hy => hx.mul hy) isUnit_one h

theorem unit_nodes {x : Fin n → R} (hx : ∀ i j, i < j → IsUnit (x j - x i)) :
    IsUnit (vandermonde x).det := by
  rw [det_vandermonde]
  exact units_product _ _ fun i _ => units_product _ _ fun j hj => hx i j (mem_Ioi.mp hj)

theorem matrix_recover (V : Matrix (Fin n) (Fin n) R) (hu : IsUnit V.det)
    (a : Fin n → U) (j : Fin n) :
    ∑ i, (V⁻¹ j i) • (∑ k, V i k • a k) = a j := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, ← Matrix.mul_apply, nonsing_inv_mul V hu, Matrix.one_apply]
  simp [ite_smul]

theorem submodule_recover (S : Submodule R U)
    {x : Fin n → R} (hx : ∀ i j, i < j → IsUnit (x j - x i))
    (a : Fin n → U) (h : ∀ i, (∑ k : Fin n, x i ^ k.val • a k) ∈ S)
    (j : Fin n) : a j ∈ S := by
  rw [← matrix_recover (vandermonde x) (unit_nodes hx) a j]
  exact S.sum_mem fun i _ => S.smul_mem _ (by simpa only [vandermonde_apply] using h i)

theorem distinguish_node (S : Submodule R U)
    {x : Fin n → R} (hx : ∀ i j, i < j → IsUnit (x j - x i))
    (a : Fin n → U) (j : Fin n) (h : a j ∉ S) :
    ∃ i, ∑ k : Fin n, x i ^ k.val • a k ∉ S := by
  by_contra! he
  exact h (submodule_recover S hx a he j)

end QV.Nearby
