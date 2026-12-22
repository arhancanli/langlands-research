import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Group

noncomputable section
namespace QV.Tame

/-! A central correction converts a geometric lift to a
Frobenius compatible one. The character is placed on the left. -/

variable {B R T D : Type*} [Group B] [Group R] [Group T] [Group D]
variable (ι : T →* R) (c : ∀ t g, ι t * g = g * ι t)
    (φ : B →* B) (r : B →* R) (g : R)

include c in
def adjust (η : B →* T) : B →* R where
  toFun b := ι (η b) * r b
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (ι (η y)), c (η y) (r x), mul_assoc (r x)]

theorem adjust_image (η : B →* T) (π : R →* D)
    (hπ : ∀ t, π (ι t) = 1) (b : B) :
    π (adjust ι c r η b) = π (r b) := by
  change π (ι (η b) * r b) = _
  rw [map_mul, hπ, one_mul]

theorem adjust_equivariant (δ η : B →* T)
    (he : ∀ b, g * r b * g⁻¹ = ι (δ b) * r (φ b))
    (hd : ∀ b, η (φ b) = η b * δ b) (b : B) :
    g * adjust ι c r η b * g⁻¹ = adjust ι c r η (φ b) := by
  change g * (ι (η b) * r b) * g⁻¹ = ι (η (φ b)) * r (φ b)
  rw [← mul_assoc, ← c, mul_assoc, mul_assoc, ← mul_assoc g, he, hd, map_mul, mul_assoc]

include c in
theorem defect_product (δ : B → T)
    (he : ∀ b, g * r b * g⁻¹ = ι (δ b) * r (φ b))
    (hi : Function.Injective ι)
    (x y : B) : δ (x * y) = δ x * δ y := by
  apply hi
  apply mul_right_cancel (b := r (φ (x * y)))
  rw [← he, map_mul, map_mul, map_mul, map_mul]
  have h : g * (r x * r y) * g⁻¹ = (g * r x * g⁻¹) * (g * r y * g⁻¹) := by group
  rw [h, he, he]
  simp only [mul_assoc]
  rw [← mul_assoc (ι (δ y)), c (δ y) (r (φ x)), mul_assoc (r (φ x))]

-- The CFT correction in the reverse direction is a character.
theorem ratio_product (s : B →* R) (z : B → R)
    (hz : ∀ b, s b = z b * r b)
    (hc : ∀ b t, z b * t = t * z b) (x y : B) :
    z (x * y) = z x * z y := by
  apply mul_right_cancel (b := r (x * y))
  rw [← hz, map_mul, hz, hz, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (z y), hc y (r x), mul_assoc (r x)]

end QV.Tame
