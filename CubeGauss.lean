import CubeOrth
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Untwisting the third power of the Gauss sum by multiplicative orthogonality. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R]

theorem units_orth (χ η : MulChar R ℂ) :
    (∑ a : Rˣ, χ a * star (η a)) =
      if χ = η then (Fintype.card Rˣ : ℂ) else 0 := by
  simp only [MulChar.star_apply', ← MulChar.mul_apply]
  split_ifs with h
  · simp [h]
  have hn : χ * η⁻¹ ≠ 1 := mt mul_inv_eq_one.mp h
  rw [Ne, MulChar.ext_iff] at hn
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  rw [MulChar.one_apply_coe] at hb
  refine eq_zero_of_mul_eq_self_left hb ?_
  simp only [mul_sum, ← map_mul]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective b) _ _ fun v => rfl

variable [Fintype (MulChar R ℂ)]
theorem char_sum (a : Rˣ) :
    (∑ χ : MulChar R ℂ, χ a) = if a = 1 then (Fintype.card Rˣ : ℂ) else 0 := by
  split_ifs with h
  · have hh := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hh
    simp [h,hh]
  obtain ⟨η,hη⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ
    (mt Units.val_eq_one.mp h)
  refine eq_zero_of_mul_eq_self_left hη ?_
  simp only [mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective η) _ _ fun v => rfl

def gauss (ψ : AddChar R ℂ) (χ : MulChar R ℂ) :=
  ∑ a : Rˣ, χ (↑a⁻¹ : R) * ψ a

omit [Fintype (MulChar R ℂ)] in
theorem gauss_cube (ψ : AddChar R ℂ) (χ : MulChar R ℂ) :
    gauss ψ χ ^ 3 =
    ∑ v : Triple R, χ (↑(product v)⁻¹ : R) * ψ (phase v) := by
  rw [pow_succ,sq,mul_assoc]
  unfold gauss
  simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [product,phase,mul_inv, Units.val_mul, map_mul,AddChar.map_add_eq_mul]
  ring

theorem gauss_invert (ψ : AddChar R ℂ) (z : Rˣ) :
    (∑ χ : MulChar R ℂ, gauss ψ χ ^ 3 * χ z) =
                 (Fintype.card Rˣ : ℂ) * complete ψ z := by
  simp only [gauss_cube,sum_mul]
  rw [Finset.sum_comm,complete,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [mul_right_comm _ (ψ (phase v)) _, ← map_mul, ← Units.val_mul]
  rw [← sum_mul, char_sum]
  simp only [inv_mul_eq_one]
  split <;> simp

end QV.Cube
