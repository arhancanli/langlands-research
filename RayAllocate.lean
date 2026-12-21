import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Ordered splittings of a multiset into labelled submultisets. -/
noncomputable section
namespace QV.RayAllocate
open Finset

variable {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]

theorem label_exists [DecidableEq ι] (n : ℕ) (r : ι → ℕ) (h : ∑ i, r i = n) :
    ∃ f : Fin n → ι, ∀ i, Fintype.card {a : Fin n // f a = i} = r i := by
  classical
  let e : Fin n ≃ Σ i, Fin (r i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simpa using h.symm)
  refine ⟨fun a => (e a).1,fun i => ?_⟩
  let g : Fin (r i) → {a : Fin n // (e a).1 = i} :=
    fun j => ⟨e.symm ⟨i,j⟩,by simp⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      have h' := e.symm.injective (congrArg Subtype.val he)
      simpa using h'
    · rintro ⟨a,ha⟩
      refine ⟨ha ▸ (e a).2, ?_⟩
      apply Subtype.ext
      change e.symm _ = a
      apply e.injective
      rw [Equiv.apply_symm_apply]
      cases ha
      rfl
  exact (Fintype.card_of_bijective hg).symm.trans (Fintype.card_fin _)

theorem bound (r : κ → α → ι → ℕ) (n : α → ℕ)
    (ht : ∀ k a, ∑ i, r k a i = n a) (hin : Function.Injective r) :
    Fintype.card κ ≤ Fintype.card ι ^ ∑ a, n a := by
  classical
  choose g hg using fun k a => label_exists (n a) (r k a) (ht k a)
  have hgin : Function.Injective g := by
    intro k l h
    apply hin
    funext a i
    rw [← hg k a i,← hg l a i,h]
  have hc := Fintype.card_le_of_injective g hgin
  rw [Fintype.card_pi] at hc
  simpa only [Fintype.card_fun, Fintype.card_fin,prod_pow_eq_pow_sum] using hc

omit [Fintype κ] [Fintype ι] in
theorem finite_fibres [DecidableEq ι] (s : Finset κ) (f : κ → ι) (n : ℕ)
    (hf : ∀ i ∈ s.image f, (s.filter (fun k => f k = i)).card ≤ n) :
    s.card ≤ n * (s.image f).card := by
  exact card_le_mul_card_image_of_maps_to (fun k hk => mem_image_of_mem _ hk) n hf
end QV.RayAllocate
