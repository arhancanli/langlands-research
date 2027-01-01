import CoprimeContact
import Mathlib.Data.Fintype.EquivFin

namespace QV.Coprime
open Finset

/-- Ties are allowed. A finite subset minimizes the sum at its
cardinality exactly when every inside weight is ≤ every outside weight. -/
theorem exchange_iff {A : Type*} (w : A → ℚ) (s : Finset A) :
    (∀ t : Finset A, t.card = s.card → ∑ x ∈ s, w x ≤ ∑ x ∈ t, w x) ↔
      ∀ x ∈ s, ∀ y ∉ s, w x ≤ w y := by
  classical
  constructor
  · intro h x hx y hy
    have no : y ∉ s.erase x := by simp [hy]
    have le := h (insert y (s.erase x)) (by rw [card_insert_of_notMem no,card_erase_add_one hx])
    rw [sum_insert no,sum_erase_eq_sub hx] at le
    linarith
  · intro h t eq
    let e := Finset.equivOfCardEq (card_sdiff_comm eq.symm)
    have bound : (∑ i ∈ s \ t, w i) ≤ ∑ j ∈ t \ s, w j := by
      rw [← sum_coe_sort (s \ t) w, ← sum_coe_sort (t \ s) w,
           ← Equiv.sum_comp e (fun j => w j.val)]
      apply sum_le_sum
      intro i _
      exact h _ (mem_sdiff.mp i.property).1 _ (mem_sdiff.mp (e i).property).2
    have a := sum_sdiff (f := w) (show t ⊆ s ∪ t from subset_union_right)
    have b := sum_sdiff (f := w) (show s ⊆ s ∪ t from subset_union_left)
    rw [show (s ∪ t) \ t = s \ t by ext; simp; tauto] at a
    rw [show (s ∪ t) \ s = t \ s by ext; simp; tauto] at b
    linarith

variable {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]

theorem rectangle [Fintype I] {s : Finset (I × J)} (j : J)
    (full : ∀ i, row s i = ∅ ∨ row s i = univ) :
    s = col s j ×ˢ (univ : Finset J) := by
  ext ⟨i,v⟩
  simp only [mem_product,mem_univ,and_true,col,mem_filter,true_and]
  have hg (u : J) : (i,u) ∈ s ↔ u ∈ row s i := by simp [row]
  rw [hg v,hg j]
  rcases full i with e|e <;> simp [e]

omit [DecidableEq I] [DecidableEq J] in
theorem rectangle_test (x : I → ℚ) (y : J → ℚ) (u : Finset I) :
    (∀ t : Finset (I × J), t.card = (u ×ˢ (univ : Finset J)).card →
      cost x y (u ×ˢ univ) ≤ cost x y t) ↔
      ∀ i ∈ u, ∀ i' ∉ u, ∀ j j', y j - y j' ≤ x i' - x i := by
  constructor
  · intro h i hi i' hi' j j'
    have q := (exchange_iff (fun a : I × J => x a.1 + y a.2) (u ×ˢ univ)).mp h
      (i,j) (by simp [hi]) (i',j') (by simp [hi'])
    dsimp at q
    linarith
  · intro h
    apply (exchange_iff (fun a : I × J => x a.1 + y a.2) (u ×ˢ univ)).mpr
    rintro ⟨i,j⟩ h1 ⟨i',j'⟩ h2
    simp at h1 h2
    dsimp
    linarith [h i h1 i' h2 j j']

end QV.Coprime
