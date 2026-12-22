import Mathlib.GroupTheory.OrderOfElement

noncomputable section
namespace QV.Tame

/-! Removing a Frobenius defect on a divisible character group.
No classification of divisible groups is needed. -/

variable {A : Type*} [AddCommGroup A] (f : A →+ A)

theorem finite_defect_index [Finite A] :
    f.range.index = Nat.card f.ker := by
  apply mul_right_cancel₀ (show Nat.card f.range ≠ 0 from Nat.card_pos.ne')
  rw [f.range.index_mul_card, AddSubgroup.card_ker_mul_card_range]

theorem local_defect [Finite A] (y : A) :
    ∃ x, f x = Nat.card f.ker • y := by
  rw [← finite_defect_index]
  exact f.range.nsmul_index_mem y

theorem stable_kernel_card (B : AddSubgroup A)
    (hb : f.ker ≤ B) (hf : ∀ a ∈ B, f a ∈ B) :
    Nat.card ((f.comp B.subtype).codRestrict B
      (fun b => hf b b.property)).ker = Nat.card f.ker := by
  apply Nat.card_congr
  let e := (f.comp B.subtype).codRestrict B (fun b => hf b b.property)
  exact (show e.ker ≃ f.ker from
    { toFun := fun b => ⟨b.val.val, congrArg Subtype.val
        (show e b.val = (0 : B) from b.property)⟩
      invFun := fun a => ⟨⟨a.val, hb a.property⟩,
        show e ⟨a.val, hb a.property⟩ = 0 from Subtype.ext a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

theorem defect_surjective [Finite f.ker]
    (div : ∀ n : ℕ, n ≠ 0 → ∀ a : A, ∃ y, n • y = a)
    (stable : ∀ y : A, ∃ B : AddSubgroup A, Finite B ∧
      y ∈ B ∧ f.ker ≤ B ∧ ∀ b ∈ B, f b ∈ B) :
    Function.Surjective f := by
  intro a
  obtain ⟨y, hy⟩ := div (Nat.card f.ker) Nat.card_pos.ne' a
  obtain ⟨B, hfin, hmem, hb, hf⟩ := stable y
  let : Finite B := hfin
  let e := (f.comp B.subtype).codRestrict B (fun b => hf b b.property)
  obtain ⟨x, hx⟩ := local_defect e ⟨y, hmem⟩
  have eq : Nat.card e.ker = Nat.card f.ker := stable_kernel_card f B hb hf
  rw [eq] at hx
  refine ⟨x.val, ?_⟩
  exact (congrArg (fun b : B => b.val) hx).trans hy

end QV.Tame
