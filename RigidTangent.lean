import RigidContract

/-! Tangent splitting for the scheme of equivariant transported products.
One inner correction works simultaneously for every group element. -/
noncomputable section
namespace QV.Rigidity
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def innerOp (A : Mat ι K) : Operator ι K where
  toFun x := A*x-x*A
  map_add' x y := by rw [mul_add,add_mul]; abel
  map_smul' r x := by simp [smul_sub]

theorem inner_apply (A x : Mat ι K) : innerOp A x = A*x-x*A := rfl

theorem inner_leibniz (A : Mat ι K) : Leibniz (innerOp A) := by
  intro x y
  simp only [inner_apply,mul_sub,sub_mul,mul_assoc]
  abel

def implementer (X : Operator ι K) := (Fintype.card ι : K)⁻¹ • contraction X

def projection (X : Operator ι K) := innerOp (implementer X)

theorem project_derivation (hn : (Fintype.card ι : K) ≠ 0)
    {X : Operator ι K} (hx : Leibniz X) : projection X = X := by
  apply LinearMap.ext
  intro A
  change (implementer X * A - A * implementer X) = _
  rw [implementer,smul_mul_assoc,mul_smul_comm,← smul_sub,contract_derivation hx,
      add_sub_cancel_right,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hn]

theorem projection_sq (hn : (Fintype.card ι : K) ≠ 0) (X : Operator ι K) :
    projection (projection X) = projection X :=
  project_derivation hn (inner_leibniz _)

theorem projection_sub (X Y : Operator ι K) :
    projection (X-Y) = projection X - projection Y := by
  apply LinearMap.ext
  intro a
  simp only [projection,implementer,contraction_sub,smul_sub,inner_apply,
    mul_sub,sub_mul,LinearMap.sub_apply]
  abel

def transport (g h : Mat ι K) (X : Operator ι K) : Operator ι K where
  toFun a := g * X (h*a*g) * h
  map_add' a b := by simp only [mul_add,add_mul,map_add]
  map_smul' r a := by simp

theorem transport_apply (g h : Mat ι K) (X : Operator ι K) (a : Mat ι K) :
    transport g h X a = g * X (h*a*g) * h := rfl

theorem transport_sub (g h : Mat ι K) (X Y : Operator ι K) :
    transport g h (X-Y) = transport g h X - transport g h Y := by
  exact LinearMap.ext fun a => by simp only [transport_apply,LinearMap.sub_apply,mul_sub,sub_mul]

theorem projection_natural (X : Operator ι K) (g h : Mat ι K)
    (hg : g*h = 1) (hh : h*g = 1) :
    projection (transport g h X) = transport g h (projection X) := by
  apply LinearMap.ext
  intro a
  have he := contract_change X (transport g h X) g h hh (transport_apply g h X)
  have hg' (b : Mat ι K) : g*(h*b) = b := by rw [← mul_assoc,hg,one_mul]
  simp only [projection,implementer,inner_apply,transport_apply,he,
    smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,mul_assoc,hg',hg,mul_one]

def variation (X : Operator ι K) (a b : Mat ι K) :=
  X a * b + a * X b - X (a*b)

theorem variation_transport (X : Operator ι K) (g h a b : Mat ι K)
    (hg : g*h = 1) :
    variation (transport g h X) a b = g * variation X (h*a*g) (h*b*g) * h := by
  have hg' (c : Mat ι K) : g*(h*c) = c := by rw [← mul_assoc,hg,one_mul]
  simp only [variation,transport_apply,mul_sub,sub_mul,mul_add,add_mul,mul_assoc,hg',
    hg,mul_one]

omit [DecidableEq ι] in
theorem variation_kernel {X Y : Operator ι K}
    (e : ∀ a b, variation Y a b = variation X a b) : Leibniz (Y-X) := by
  intro a b
  simp only [LinearMap.sub_apply,sub_mul,mul_sub]
  have h := e a b
  unfold variation at h
  calc
    _ = Y a * b + a * Y b - (X a * b + a * X b) := by
      rw [← sub_eq_zero]
      calc
        _ = (X a * b + a * X b - X (a * b)) - (Y a * b + a * Y b - Y (a*b)) := by abel
        _ = 0 := by rw [h,sub_self]
    _ = _ := by abel

theorem tangent_split (hn : (Fintype.card ι : K) ≠ 0)
    (X : Operator ι K) (g h : Mat ι K) (hg : g*h = 1) (hh : h*g = 1)
    (he : ∀ a b, g * variation X (h*a*g) (h*b*g) * h = variation X a b) :
    transport g h (X-projection X) = X-projection X := by
  have hd : Leibniz (transport g h X-X) :=
    variation_kernel (fun a b => (variation_transport X g h a b hg).trans (he _ _))
  have hp := project_derivation hn hd
  rw [projection_sub,projection_natural _ _ _ hg hh] at hp
  rw [transport_sub]
  calc
    _ = X - projection X +
      ((transport g h X - X) - (transport g h (projection X) - projection X)) := by abel
    _ = X - projection X := by rw [hp,sub_self,add_zero]

theorem simultaneous_correction (hn : (Fintype.card ι : K) ≠ 0)
    {Γ : Type} (X : Operator ι K) (g h : Γ → Mat ι K)
    (hg : ∀ s, g s*h s = 1) (hh : ∀ s, h s*g s = 1)
    (he : ∀ s a b, g s * variation X (h s*a*g s) (h s*b*g s) * h s = variation X a b) :
    ∃ (A : Mat ι K) (Z : Operator ι K),
      X = innerOp A + Z ∧ ∀ s, transport (g s) (h s) Z = Z := by
  refine ⟨implementer X,X-projection X,?_,fun s =>
    tangent_split hn X _ _ (hg s) (hh s) (he s)⟩
  unfold projection
  abel

end QV.Rigidity
