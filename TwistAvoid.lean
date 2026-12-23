import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace QV.Twists

open Finset

variable {G H ι : Type*} [Group G] [Group H] [Fintype G] [Fintype H]

theorem count_surjective_kernel (f : G →* H) [DecidableEq H]
    (h : Function.Surjective f) :
    (univ.filter fun g : G => f g = 1).card * Fintype.card H = Fintype.card G := by
  classical
  have hk : Nat.card f.ker = (univ.filter fun g : G => f g=1).card := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← hk]
  exact Subgroup.card_ker_mul_card_of_surjective h

omit [Group G] in
theorem union_estimate (s : Finset ι) [DecidableEq G]
    (E : ι → Finset G) (p : ℕ)
    (he : ∀ i ∈ s, (E i).card * p ≤ Fintype.card G) :
    (s.biUnion E).card * p ≤ s.card * Fintype.card G := by
  apply le_trans (Nat.mul_le_mul_right p card_biUnion_le)
  rw [sum_mul]
  exact le_trans (sum_le_sum he) (by simp)

theorem avoid_kernels (s : Finset ι) (f : ι → G →* H)
    (h : ∀ i ∈ s, Function.Surjective (f i))
    (hs : s.card < Fintype.card H) :
    ∃ g, ∀ i ∈ s, f i g ≠ 1 := by
  classical
  let E := fun i => (univ.filter fun x => f i x=1)
  have hl : (s.biUnion E).card < (univ : Finset G).card := by
    rw [card_univ]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Fintype.card H))
    apply lt_of_le_of_lt (union_estimate s E _ (fun i hi =>
      (count_surjective_kernel (f i) (h i hi)).le))
    rw [Nat.mul_comm (Fintype.card G)]
    exact Nat.mul_lt_mul_of_pos_right hs Fintype.card_pos
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨g,fun i hi h1 => hg (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h1⟩⟩)⟩

omit [Group G] in
theorem separated_proportion (s : Finset ι) [DecidableEq G] (E : ι → Finset G) (p : ℕ)
    (hp : p > 0) (hs : 10*s.card ≤ p)
    (he : ∀ i ∈ s, (E i).card * p ≤ Fintype.card G) :
    9*Fintype.card G ≤ 10*(univ \ s.biUnion E).card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have ht := Nat.mul_le_mul_left 10 (union_estimate s E p he)
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ hs)
  rw [Nat.mul_comm p] at hh
  have hx := Nat.le_of_mul_le_mul_right hh hp
  omega

end QV.Twists
