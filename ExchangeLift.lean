import Mathlib.GroupTheory.IsPerfect

/-! Recovering a commuting lift from its projective quotient.
The last result also controls the ambiguity of a rank-two lift. -/
namespace QV.Exchange
variable {S H P Γ : Type*} [Group S] [Group H] [Group P] [Group Γ]

def diff (a b : S →* H) (h : ∀ x y, Commute ((a x)⁻¹ * b x) (a y)) : S →* H where
  toFun x := (a x)⁻¹ * b x
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (a x)⁻¹,
      ← mul_assoc, (h x y).inv_right.eq.symm, mul_assoc]

theorem discrepancy (d : H →* P) (a b : S →* H)
    (heq : ∀ s, d (a s) = d (b s)) (x : S) :
    (a x)⁻¹ * b x ∈ d.ker := by
  simp [MonoidHom.mem_ker, heq]

theorem perfect_trivial [Group.IsPerfect S] (u : S →* H)
    (hc : ∀ x y, Commute (u x) (u y)) (s : S) : u s = 1 := by
  have h : commutator S ≤ u.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv, (hc x y).eq]
    simp [mul_assoc]
  exact h (Group.IsPerfect.mem_commutator)

theorem lift_unique [Group.IsPerfect S] (d : H →* P) (a b : S →* H)
    (heq : ∀ s, d (a s) = d (b s))
    (ha : ∀ x ∈ d.ker, ∀ s, Commute x (a s))
    (hb : ∀ x ∈ d.ker, ∀ s, Commute x (b s)) : a = b := by
  have h := fun x y => ha _ (discrepancy d a b heq x) y
  have hc : ∀ x y, Commute (diff a b h x) (diff a b h y) :=
    fun x y => (h x y).inv_right.mul_right (hb _ (discrepancy d a b heq x) y)
  exact MonoidHom.ext fun s => inv_mul_eq_one.mp (perfect_trivial (diff a b h) hc s)

theorem recover [Group.IsPerfect S] (d : H →* P) (a b : S →* H)
    (heq : ∀ s, d (a s) = d (b s))
    (ha : ∀ x ∈ d.ker, ∀ s, Commute x (a s))
    (hb : ∀ x ∈ d.ker, ∀ s, Commute x (b s))
    (u v : Γ →* H) (r : Γ →* S)
    (h : ∀ w, u w * a (r w) = v w * b (r w)) : u = v ∧ a = b := by
  have e := lift_unique d a b heq ha hb
  subst b
  exact ⟨MonoidHom.ext fun w => mul_right_cancel (h w), rfl⟩

theorem central_lifts (d : H →* P) (a b : Γ →* H)
    (heq : ∀ s, d (a s) = d (b s)) (hc : ∀ x ∈ d.ker, ∀ h, Commute x h) :
    ∃ χ : Γ →* d.ker, ∀ w, b w = a w * (χ w).val := by
  let χ := diff a b (fun x y => hc _ (discrepancy d a b heq x) (a y))
  refine ⟨χ.codRestrict d.ker (discrepancy d a b heq), fun w => ?_⟩
  change b w = a w * ((a w)⁻¹ * b w)
  rw [mul_inv_cancel_left]

end QV.Exchange
