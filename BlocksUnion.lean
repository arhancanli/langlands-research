import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A polynomial identity turning a sum over sets of rows into a sum
over sets of characters. The two variables may be specialized independently. -/
namespace QV.Blocks
open Finset

variable {I J R : Type*} [DecidableEq J] [CommRing R]

theorem column_sum (z : R) (D U : Finset J) (hU : U ⊆ D) :
    (1+z)^U.card = ∑ S ∈ D.powerset, if U ⊆ S then
      (1+z)^S.card * (-z)^(D.card-S.card) else 0 := by
  let g : J → R := fun i => if i ∈ U then 0 else -z
  have main : (1+z)^U.card = ∏ i ∈ D, ((1+z)+g i) := by
    have hf : D.filter (· ∈ U) = U := by
      ext i
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hi => hU hi
    calc
      _ = ∏ _i ∈ D.filter (· ∈ U), (1+z) := by rw [hf, prod_const]
      _ = _ := by
        rw [prod_filter]
        refine prod_congr rfl ?_
        intro i _
        by_cases h : i ∈ U <;> simp [g,h]
  rw [main,prod_add (fun _ => 1+z) g]
  refine sum_congr rfl ?_
  intro S hS
  rw [prod_const]
  split
  next h =>
    have he : ∏ i ∈ D \ S, g i = ∏ _i ∈ D \ S, -z := by
      refine prod_congr rfl ?_
      intro i hi
      exact ite_eq_right (fun h' => (mem_sdiff.mp hi).2 (h h'))
    rw [he, prod_const, card_sdiff_of_subset (mem_powerset.mp hS)]
  next h =>
    obtain ⟨i,hi,hs⟩ := not_subset.mp h
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hU hi,hs⟩) (show g i = 0 from ite_eq_left hi), mul_zero]

theorem row_sum (x : R) (A : Finset I) (M : I → Finset J) (S : Finset J) :
    (∑ T ∈ A.powerset, if T.biUnion M ⊆ S then x^T.card else 0) =
    (1+x)^(A.filter (fun i => M i ⊆ S)).card := by
  let f : I → R := fun i => if M i ⊆ S then x else 0
  have E : (1+x)^(A.filter (fun i => M i ⊆ S)).card = ∏ i ∈ A, (1+f i) := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl ?_
    intro i _
    by_cases h : M i ⊆ S <;> simp [f,h]
  rw [E,prod_one_add]
  refine sum_congr rfl ?_
  intro T _
  simp only [f,prod_ite_zero,prod_const,biUnion_subset_iff_forall_subset]

theorem union_transform (x z : R) (A : Finset I) (D : Finset J) (M : I → Finset J)
    (h : ∀ i ∈ A, M i ⊆ D) :
    (∑ T ∈ A.powerset, x^T.card * (1+z)^(T.biUnion M).card) =
    ∑ S ∈ D.powerset, (1+x)^(A.filter (fun i => M i ⊆ S)).card *
      ((1+z)^S.card * (-z)^(D.card-S.card)) := by
  calc
    _ = ∑ T ∈ A.powerset, ∑ S ∈ D.powerset,
        (if T.biUnion M ⊆ S then x^T.card else 0) *
        ((1+z)^S.card * (-z)^(D.card-S.card)) := by
      refine sum_congr rfl ?_
      intro T hT
      have ht : T.biUnion M ⊆ D := biUnion_subset_iff_forall_subset.mpr
        (fun i hi => h i (mem_powerset.mp hT hi))
      rw [column_sum z D _ ht,mul_sum]
      refine sum_congr rfl ?_
      intro S _
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro S _
      rw [← sum_mul,row_sum]

end QV.Blocks
