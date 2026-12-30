import TripMackey

noncomputable section
namespace QV.OrbitClass

open Trial

variable {A B C V k : Type*} [Group A] [Group B] [Group C] [Field k]
  [AddCommGroup V] [Module k V] (l : A →* B) (j : B →* C) (π : A →* Module.End k V)

/-- Right translation in the covariant model of finite-index induction. -/
def shift : B →* Module.End k (sections l π) where
  toFun b :=
    { toFun := fun f => ⟨fun x => f.val (x*b), by
        intro a x
        dsimp only
        rw [mul_assoc]
        exact f.property a _⟩
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_one x)
  map_mul' := by
    intro b y
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_assoc x b y).symm

theorem shift_apply (b : B) (f : sections l π) (x : B) :
    (shift l π b f).val x = f.val (x*b) := rfl

/-- Induction in stages. The first induction may be regular even when the second is singular. -/
def stages : sections (j.comp l) π ≃ₗ[k] sections j (shift l π) where
  toFun f := ⟨fun z => ⟨fun x => f.val (j x * z), by
      intro a b
      dsimp only
      rw [map_mul,mul_assoc]
      exact f.property a _⟩, by
    intro b z
    apply Subtype.ext
    funext x
    change f.val (j x * (j b * z)) = f.val (j (x * b) * z)
    rw [map_mul,mul_assoc]⟩
  invFun F := ⟨fun z => (F.val z).val 1, by
    intro a z
    change (F.val (j (l a) * z)).val 1 = π a ((F.val z).val 1)
    rw [F.property,shift_apply,one_mul]
    simpa using (F.val z).property a 1⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext z
    change f.val (j 1 * z) = f.val z
    rw [map_one,one_mul]
  right_inv := by
    intro F
    apply Subtype.ext
    funext z
    apply Subtype.ext
    funext x
    change (F.val (j x * z)).val 1 = (F.val z).val x
    rw [F.property,shift_apply,one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stages_at (f : sections (j.comp l) π) (z : C) (x : B) :
    ((stages l j π f).val z).val x = f.val (j x * z) := rfl

theorem stages_shift (f : sections (j.comp l) π) (c : C) :
    stages l j π (shift _ _ c f) = shift j (shift l π) c (stages l j π f) := by
  apply Subtype.ext
  funext z
  apply Subtype.ext
  funext x
  change f.val (j x * z * c) = f.val (j x * (z*c))
  rw [mul_assoc]

/-- The projection of an induced module to the identity block is equivariant. -/
theorem identity_block (f : sections l π) (a : A) :
    (shift l π (l a) f).val 1 = π a (f.val 1) := by
  rw [shift_apply,one_mul]
  simpa using f.property a 1

theorem translates_detect (f g : sections l π) :
    f = g ↔ ∀ b, (shift l π b f).val 1 = (shift l π b g).val 1 := by
  constructor
  · rintro rfl b
    rfl
  · intro h
    apply Subtype.ext
    funext x
    simpa only [shift_apply, one_mul] using h x

end QV.OrbitClass
