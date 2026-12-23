import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra

noncomputable section
namespace QV.Sixfold

open Finset

variable {ι K L : Type*} [DecidableEq ι] [CommGroup K] [AddCancelCommMonoid L]

/-- One replacement preserving the product preserves the entire list.
Testing an arbitrary function handles repeated values and all powers. -/
theorem exchange (x : ι → K) (s t : Finset ι) (g : K → L)
    (hc : s.card = t.card) (hd : (s \ t).card ≤ 1)
    (h : ∏ i ∈ s, x i = ∏ i ∈ t, x i) :
    ∑ i ∈ s, g (x i) = ∑ i ∈ t, g (x i) := by
  apply (sum_sdiff_eq_sum_sdiff_iff (f := fun i => g (x i))).mp
  have he := card_sdiff_eq_card_sdiff_iff.mpr hc
  have hp := prod_sdiff_eq_prod_sdiff_iff.mpr h
  rcases Nat.eq_zero_or_pos (s \ t).card with hz | hz
  · have ht : (t \ s).card = 0 := by omega
    rw [card_eq_zero.mp hz, card_eq_zero.mp ht]
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (s \ t).card = 1 by omega)
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (t \ s).card = 1 by omega)
  simp only [hu,hv,prod_singleton] at hp
  simp only [hu,hv,sum_singleton,hp]

variable [Fintype ι]

theorem triples_overlap (s t : Finset ι) (hs : s.card = 3) :
    (s \ t).card ≤ 1 ∨ (s \ tᶜ).card ≤ 1 := by
  have h := card_sdiff_add_card_inter s t
  rw [sdiff_eq_inter_compl s tᶜ,compl_compl]
  omega

theorem products_compl (x : ι → K) (t : Finset ι)
    (h : (∏ i, x i) = (∏ i ∈ t, x i)^2) :
    ∏ i ∈ tᶜ, x i = ∏ i ∈ t, x i := by
  have h' := prod_sdiff (f := x) (subset_univ t)
  rw [← show tᶜ = univ \ t from rfl, h, pow_two] at h'
  exact mul_right_cancel h'

theorem equal_triples (x : ι → K) (s t : Finset ι) (g : K → L)
    (h6 : Fintype.card ι = 6) (hs : s.card = 3) (ht : t.card = 3)
    (h : ∏ i ∈ s, x i = ∏ i ∈ t, x i)
    (hw : (∏ i, x i) = (∏ i ∈ t, x i)^2) :
    (∑ i ∈ s, g (x i) = ∑ i ∈ t, g (x i)) ∨
      (∑ i ∈ s, g (x i) = ∑ i ∈ tᶜ, g (x i)) := by
  rcases triples_overlap s t hs with ha | hb
  · exact .inl (exchange x s t g (hs.trans ht.symm) ha h)
  right
  have hc : s.card = tᶜ.card := by rw [card_compl,h6,ht,hs]
  exact exchange x s tᶜ g hc hb (h.trans (products_compl x t hw).symm)

end QV.Sixfold
