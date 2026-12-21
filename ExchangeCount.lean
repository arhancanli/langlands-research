import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Counting a family of replacements without dividing by the size of a possibly
empty set. The unchanged parameter itself records each failed replacement. -/
namespace QV.Exchange
open Finset

variable {U X Y S P : Type*}
variable [Fintype S] {h r : ℕ}

theorem bounded_image [Fintype U] [Fintype Y] [DecidableEq Y]
    (f : U → Y) (n : ℕ) (hf : ∀ y, (univ.filter fun u => f u = y).card ≤ n) :
    Fintype.card U ≤ n * Fintype.card Y := by
  have b := card_le_mul_card_image (f:=f) (univ : Finset U) n (fun y _ => hf y)
  rw [card_univ] at b
  exact b.trans (Nat.mul_le_mul_left n (card_le_univ _))

theorem label_bound [DecidableEq P] (p : S → P) (slots : Finset P) (s : Finset S)
    (hs : ∀ x ∈ s, p x ∈ slots) (hr : slots.card ≤ r)
    (hp : ∀ y, (univ.filter fun x => p x = y).card ≤ h) :
    s.card ≤ h * r := by
  have hi : s.image p ⊆ slots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hs x hx
  have hk := s.card_le_mul_card_image (f:=p) h (fun y _ =>
    (card_le_card (filter_subset_filter (fun x => p x = y) (subset_univ s))).trans (hp y))
  exact hk.trans (Nat.mul_le_mul_left h ((card_le_card hi).trans hr))

theorem marked_fiber [Fintype U] [DecidableEq Y] [DecidableEq P]
    (f : U → Y) (mark : U → S) (p : S → P) (slots : Y → Finset P)
    (hrec : ∀ u v, f u = f v → mark u = mark v → u = v)
    (hslot : ∀ u, p (mark u) ∈ slots (f u)) (hr : ∀ y, (slots y).card ≤ r)
    (hp : ∀ y, (univ.filter fun x => p x = y).card ≤ h) (y : Y) :
    (univ.filter fun u => f u = y).card ≤ h * r := by
  classical
  let t := univ.filter fun u => f u = y
  have inj : Set.InjOn mark ↑t := by
    intro u hu v hv heq
    exact hrec u v ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) heq
  change t.card ≤ _
  rw [← card_image_of_injOn inj]
  apply label_bound p (slots y) _ _ (hr y) hp
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hu).2 ▸ hslot u

theorem replacement [Fintype X] [Fintype Y] [DecidableEq P]
    (f : X × S → Y) (p : S → P) (slots : Y → Finset P)
    (hrec : ∀ x x' s, f (x,s) = f (x',s) → x = x')
    (hslot : ∀ x s, p s ∈ slots (f (x,s))) (hr : ∀ y, (slots y).card ≤ r)
    (hp : ∀ y, (univ.filter fun s => p s = y).card ≤ h) :
    Fintype.card X * Fintype.card S ≤ h * r * Fintype.card Y := by
  classical
  rw [← Fintype.card_prod]
  apply bounded_image f
  apply marked_fiber f Prod.snd p slots _ (fun u => hslot u.1 u.2) hr hp
  rintro ⟨x,s⟩ ⟨x',s'⟩ he hs
  change s = s' at hs
  subst s'
  exact Prod.ext (hrec x x' s he) rfl

theorem density [Fintype X] [Fintype Y] [DecidableEq P]
    (f : X × S → X ⊕ Y) (p : S → P) (slots : X ⊕ Y → Finset P)
    (hrec : ∀ x x' s, f (x,s) = f (x',s) → x = x')
    (hslot : ∀ x s, p s ∈ slots (f (x,s))) (hr : ∀ z, (slots z).card ≤ r)
    (hp : ∀ y, (univ.filter fun s => p s = y).card ≤ h) :
    Fintype.card X * Fintype.card S ≤ h * r * (Fintype.card X + Fintype.card Y) := by
  rw [← Fintype.card_sum]
  exact replacement f p slots hrec hslot hr hp

end QV.Exchange
