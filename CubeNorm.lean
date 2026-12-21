import CubeGauss
import Mathlib.Algebra.CharP.Lemmas

/-! Gauss norm by Fourier inversion over a finite commutative ring. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R]

def Full (χ : MulChar R ℂ) :=
  ∀ t : R, ¬ IsUnit t → ∃ b : Rˣ, t * (b:R) = t ∧ χ b ≠ 1

variable [Fintype R] (ψ : AddChar R ℂ) (χ : MulChar R ℂ)
def freq (t : R) := ∑ u : Rˣ, χ (↑u⁻¹ : R) * ψ (t * u)

theorem freq_scale (t : R) (b : Rˣ) : freq ψ χ (t*b) = χ b * freq ψ χ t := by
  unfold freq
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun u => ?_
  change _ = χ b * (χ (↑(b * u)⁻¹ : R) * ψ (t * ↑(b * u)))
  rw [← mul_assoc (χ b), ← map_mul, ← Units.val_mul, mul_assoc t, ← Units.val_mul]
  simp only [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem freq_eval (hf : Full χ) (t : R) : freq ψ χ t = χ t * gauss ψ χ := by
  by_cases hu : IsUnit t
  · have he := freq_scale ψ χ 1 hu.unit
    simp only [hu.unit_spec,one_mul] at he
    simpa only [freq, gauss,one_mul] using he
  obtain ⟨b,hb,hn⟩ := hf t hu
  rw [MulChar.map_nonunit _ hu, zero_mul]
  apply eq_zero_of_mul_eq_self_left hn
  rw [← freq_scale, hb]

theorem star_phase (a : R) : star (ψ a) = ψ (-a) := by
  have hR := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite R)
  exact (AddChar.starComp_apply hR (φ:=ψ) a).trans (AddChar.inv_apply ψ a)

theorem star_gauss : star (gauss ψ χ) = ∑ a : R, χ a * ψ (-a) := by
  unfold gauss
  rw [star_sum]
  apply Fintype.sum_of_injective (fun u : Rˣ => (u:R)) Units.val_injective
  · intro i hn
    have h : ¬ IsUnit i := fun hi => hn ⟨hi.unit,hi.unit_spec⟩
    rw [MulChar.map_nonunit _ h,zero_mul]
  intro u
  rw [star_mul,star_phase,MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,
    inv_inv,mul_comm]

theorem gauss_energy (hp : ψ.IsPrimitive) (hf : Full χ) :
    gauss ψ χ * star (gauss ψ χ) = (Fintype.card R : ℂ) := by
  rw [star_gauss,mul_sum]
  simp_rw [← mul_assoc, mul_comm (gauss ψ χ) (χ _), ← freq_eval ψ χ hf]
  unfold freq
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
    show ∀ t u : R, t * u + -t = t * (u-1) by intros; ring]
  rw [sum_comm]
  simp_rw [← mul_sum,AddChar.sum_mulShift _ hp]
  simp [sub_eq_zero,Units.val_eq_one,apply_ite]

end QV.Cube
