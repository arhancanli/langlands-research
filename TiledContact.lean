import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra

noncomputable section
namespace QV.Tiled

/-! An integral rank strictly between the endpoints cannot be a
contact if two embeddings assign opposite halves of the label list
to the same two groups of summands. Only the slot counts are fixed. -/
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def initial (a : I → ℕ) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, a i ≤ a j

def below (a : I → ℕ) (L : Finset I) : Prop :=
  ∀ i ∈ L, ∀ j ∉ L, a i < a j

omit [Fintype I] in
theorem contains_or_contained (a : I → ℕ) {S L : Finset I} (h : initial a S)
    (lo : below a L) : S ⊆ L ∨ L ⊆ S := by
  by_cases x : S ⊆ L
  · exact Or.inl x
  right
  obtain ⟨i,hi,hi'⟩ := not_subset.mp x
  intro j hj
  by_contra hn
  exact (lo j hj i hi').not_ge (h i hi j hn)

omit [Fintype I] in
theorem low_initial (a : I → ℕ) {S L : Finset I} (h : initial a S)
    (lo : below a L) (sz : S.card ≤ L.card) : S ⊆ L := by
  rcases contains_or_contained a h lo with e | e
  · exact e
  · exact (eq_of_subset_of_card_le e sz).symm.subset

omit [Fintype I] in
theorem high_initial (a : I → ℕ) {S L : Finset I} (h : initial a S)
    (lo : below a L) (sz : L.card ≤ S.card) : L ⊆ S := by
  rcases contains_or_contained a h lo with e | e
  · exact (eq_of_subset_of_card_le e sz).symm.subset
  · exact e

theorem no_contact (a b : I → ℕ) (L S T : Finset I)
    (lo : below a L) (hi : below b Lᶜ) (eq : L.card = Lᶜ.card)
    (pa : initial a S) (pb : initial b T)
    (sz : S.card = T.card) (count : (S ∩ L).card = (T ∩ L).card) :
    S.card = 0 ∨ S.card = Fintype.card I := by
  by_cases h : S.card ≤ L.card
  · have sa := low_initial a pa lo h
    have tb := low_initial b pb hi (by omega)
    have dis : T ∩ L = ∅ := by
      ext x
      simp only [mem_inter, notMem_empty, iff_false]
      rintro ⟨hx,hl⟩
      exact mem_compl.mp (tb hx) hl
    rw [inter_eq_left.mpr sa, dis, card_empty] at count
    exact Or.inl count
  · have la := high_initial a pa lo (by omega)
    have lt := high_initial b pb hi (by omega)
    rw [inter_eq_right.mpr la] at count
    have te : T ∩ L = L := eq_of_subset_of_card_le inter_subset_right count.le
    have allT : T = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ L
      · exact mem_of_mem_inter_left (show x ∈ T ∩ L by rw [te]; exact hx)
      · exact lt (mem_compl.mpr hx)
    right
    rw [sz, allT, card_univ]

end QV.Tiled
