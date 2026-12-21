import CubeNorm

/-! Exact correlation at zero additive frequency, in particular the diagonal. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]

def poly (c : MulChar R ℂ → ℂ) (z : Rˣ) := ∑ χ, c χ * χ z

theorem poly_right (c : MulChar R ℂ → ℂ) (B : Rˣ) (η : MulChar R ℂ) :
   (∑ z : Rˣ, poly c z * star (η (↑(B*z) : R))) =
        (Fintype.card Rˣ : ℂ) * c η * star (η B) := by
  simp only [poly, sum_mul, Units.val_mul, map_mul, star_mul]
  rw [sum_comm]
  have he : ∀ χ : MulChar R ℂ, ∀ z : Rˣ,
      c χ * χ z * (star (η z) * star (η B)) =
       c χ * (χ z * star (η z)) * star (η B) := by intros; ring
  simp_rw [he, ← sum_mul, ← mul_sum, units_orth]
  simp [mul_ite]
  left
  ring

theorem poly_cross (c : MulChar R ℂ → ℂ) (B : Rˣ) :
   (∑ z : Rˣ, poly c z * star (poly c (B*z))) =
   (Fintype.card Rˣ : ℂ) * ∑ η, (c η * star (c η)) * star (η B) := by
  have he : ∀ z : Rˣ, star (poly c (B*z)) =
      ∑ η, star (η (↑(B*z) : R)) * star (c η) := by
    intro z
    simp only [poly,star_sum,star_mul]
  simp_rw [he,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun η _ => ?_
  rw [← sum_mul, poly_right]
  ring

def primCoeff (ψ : AddChar R ℂ) (χ : MulChar R ℂ) : ℂ :=
   if Full χ then gauss ψ χ ^ 3 else 0

omit [Fintype (MulChar R ℂ)] in
theorem prim_square {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) (χ : MulChar R ℂ) :
   primCoeff ψ χ * star (primCoeff ψ χ) =
      if Full χ then (Fintype.card R : ℂ)^3 else 0 := by
  unfold primCoeff
  split_ifs with h
  · rw [star_pow, ← mul_pow, gauss_energy ψ χ hp h]
  simp

def primitiveKernel (ψ : AddChar R ℂ) (z : Rˣ) :=
     poly (primCoeff ψ) z / ((Fintype.card R : ℂ) * (Fintype.card Rˣ : ℂ))

theorem kernel_cross {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) (B : Rˣ) :
   (∑ z : Rˣ, primitiveKernel ψ z * star (primitiveKernel ψ (B*z))) =
    (Fintype.card R : ℂ)/(Fintype.card Rˣ : ℂ)
      * ∑ χ : MulChar R ℂ, if Full χ then star (χ B) else 0 := by
  unfold primitiveKernel
  simp only [star_div₀, star_mul,star_natCast,div_mul_div_comm,← sum_div,
    poly_cross,prim_square hp]
  rw [mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun η _ => ?_
  have hq := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Fintype.card_pos (α:=R)).ne'
  have hφ := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Fintype.card_pos (α:=Rˣ)).ne'
  split_ifs
  · field_simp
  · simp

theorem kernel_diag {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) :
   (∑ z : Rˣ, primitiveKernel ψ z * star (primitiveKernel ψ z)) =
      (Fintype.card R : ℂ)/(Fintype.card Rˣ : ℂ)
        * ((univ.filter (Full (R:=R))).card : ℂ) := by
  simpa using kernel_cross hp 1

end QV.Cube
