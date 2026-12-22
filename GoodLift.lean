import Mathlib.Algebra.Group.Hom.Basic

noncomputable section
namespace QV.Good

/- Central lifting, using multiplicative cochains. A section need
not preserve the identity. The coboundary correction below also
normalizes the resulting section at the identity. -/
variable {Γ H L : Type*} [Group Γ] [Group H] [Group L]
variable (π : H →* L) (ρ : Γ →* L) (s : Γ → H)

def defect (x y : Γ) : H := s x * s y * (s (x*y))⁻¹

theorem defect_eq (x y : Γ) : defect s x y * s (x*y) = s x * s y := by
  simp [defect, mul_assoc]

theorem defect_ker (lifted : ∀ x, π (s x) = ρ x) (x y : Γ) :
    π (defect s x y) = 1 := by
  unfold defect
  rw [map_mul, map_mul, map_inv, lifted, lifted, lifted, map_mul, mul_inv_cancel]

theorem defect_cocycle (cen : ∀ h, π h = 1 → ∀ t, h*t=t*h)
    (lifted : ∀ x, π (s x) = ρ x) (x y z : Γ) :
    defect s x y * defect s (x*y) z = defect s y z * defect s x (y*z) := by
  apply mul_right_cancel (b := s (x*(y*z)))
  rw [mul_assoc, mul_assoc (defect s y z), defect_eq, ← mul_assoc (defect s y z),
      cen _ (defect_ker π ρ s lifted y z), mul_assoc (s x), defect_eq,
      ← mul_assoc x, defect_eq, ← mul_assoc, defect_eq, mul_assoc]

variable (b : Γ → H)

theorem corrected_mul (hc : ∀ x t, b x * t = t * b x)
    (split : ∀ x y, defect s x y = b x * b y * (b (x*y))⁻¹)
    (x y : Γ) :
    (b (x*y))⁻¹ * s (x*y) = ((b x)⁻¹ * s x) * ((b y)⁻¹ * s y) := by
  have h := defect_eq s x y
  rw [split, mul_assoc] at h
  apply mul_left_cancel (a := b x * b y)
  rw [h, ← mul_assoc (b x*b y), mul_assoc (b x) (b y), hc y,
    ← mul_assoc (b x), mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left]

theorem corrected_lift (cen : ∀ h, π h = 1 → ∀ t, h*t=t*h)
    (lifted : ∀ x, π (s x) = ρ x) (triv : ∀ x, π (b x) = 1)
    (split : ∀ x y, defect s x y = b x * b y * (b (x*y))⁻¹) :
    ∃ f : Γ →* H, π.comp f = ρ ∧ ∀ x, f x = (b x)⁻¹ * s x := by
  let f : Γ →* H := MonoidHom.mk' (fun x => (b x)⁻¹ * s x) (corrected_mul s b (fun x => cen (b x) (triv x)) split)
  refine ⟨f, ?_, fun _ => rfl⟩
  ext x
  change π ((b x)⁻¹ * s x) = ρ x
  rw [map_mul, map_inv, triv, lifted, inv_one, one_mul]

end QV.Good
