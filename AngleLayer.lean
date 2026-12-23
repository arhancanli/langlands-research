import AngleDifference

noncomputable section
namespace QV.Angle

open Subgroup SemidirectProduct
variable {N C : Type*} [CommGroup N] [CommGroup C] (φ : C →* MulAut N)

def layer (P : Subgroup N) (hp : Stable φ P) : Subgroup (SemidirectProduct N C φ) where
  carrier := {x | x.left ∈ P}
  one_mem' := P.one_mem
  mul_mem' := fun {x _y} hx hy => P.mul_mem hx (hp x.right _ hy)
  inv_mem' := fun {_x} hx => hp _ _ (P.inv_mem hx)

theorem layer_top :
    layer φ ⊤ (fun _ _ _ => mem_top _) = ⊤ := by
  ext x
  exact iff_of_true (mem_top x.left) (mem_top x)

theorem left_conjugation (x y : SemidirectProduct N C φ) :
    (x*y*x⁻¹).left = (x.left / φ y.right x.left) * φ x.right y.left := by
  rw [mul_left,mul_left,mul_right,inv_left]
  have h : φ (x.right*y.right) * φ x.right⁻¹ = φ y.right := by
    rw [← map_mul,mul_comm x.right y.right,mul_assoc,mul_inv_cancel,mul_one]
  rw [show φ (x.right*y.right) (φ x.right⁻¹ x.left⁻¹) = φ y.right x.left⁻¹
    from congrArg (fun u : MulAut N => u x.left⁻¹) h, map_inv,div_eq_mul_inv]
  ac_rfl

variable (h : C) (gen : ∀ c : C, ∃ k : ℕ, h^k=c)
variable {P : Subgroup N} (hp : Stable φ P)
include gen

theorem layer_normal :
    ((layer φ (P.map (diff φ h)) (next_stable φ h hp)).subgroupOf
      (layer φ P hp)).Normal := by
  constructor
  intro y hy x
  change (x.val*y.val*x.val⁻¹).left ∈ P.map (diff φ h)
  rw [left_conjugation]
  exact mul_mem (full_mem φ h hp gen _ x.property _)
    (next_stable φ h hp _ _ hy)

theorem shrink (hs : (layer φ P hp).IsSubnormal) :
    (layer φ (P.map (diff φ h)) (next_stable φ h hp)).IsSubnormal :=
  IsSubnormal.step _ _ (fun _ hy => next_le φ h hp hy) hs (layer_normal φ h gen hp)

theorem find_layer [Finite N] (k : ℕ)
    (hs : (layer φ P hp).IsSubnormal) (bound : Nat.card P ≤ k) :
    ∃ Q : Subgroup N, ∃ hq : Stable φ Q, (layer φ Q hq).IsSubnormal ∧
      ∀ x ∈ Q, φ h x = x → x = 1 := by
  induction k generalizing P with
  | zero => exact False.elim ((Nat.card_pos (α := P)).not_ge bound)
  | succ k ih =>
  by_cases he : P.map (diff φ h)=P
  · exact ⟨P,hp,hs,stable_fixed φ h hp he⟩
  have lt := card_lt_of_lt (lt_of_le_of_ne (next_le φ h hp) he)
  exact ih (next_stable φ h hp) (shrink φ h gen hp hs) (by omega)

theorem cyclic_reduction [Finite N] :
    ∃ Q : Subgroup N, ∃ hq : Stable φ Q, (layer φ Q hq).IsSubnormal ∧
      ∀ x ∈ Q, φ h x = x → x = 1 := by
  apply find_layer φ h gen (P := ⊤) (fun _ _ _ => mem_top _) (Nat.card (⊤ : Subgroup N))
  · rw [layer_top]
    exact IsSubnormal.top
  · exact le_rfl

end QV.Angle
