import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Translating one nontrivial multiplicative character extracts the
difference between the omitted vector and the mean on the nonzero orbit. -/
noncomputable section
open Finset
namespace QV.Transfer

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ρ : MulChar F ℂ}

omit [Fintype F] [DecidableEq F] in
theorem cancel_unit (ρ : MulChar F ℂ) {x : F} (hx : x ≠ 0) :
    ρ⁻¹ x * ρ x = 1 := by
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

theorem zero_sum (ρ : MulChar F ℂ) :
    (∑ u : F, ρ⁻¹ (-u) * ρ (0-u)) = (Fintype.card F : ℂ) - 1 := by
  simp_rw [zero_sub, ← MulChar.mul_apply, inv_mul_cancel]
  change ∑ x : F, (1 : MulChar F ℂ) ((Equiv.neg F) x) = _
  rw [Equiv.sum_comp (Equiv.neg F) (fun x => (1 : MulChar F ℂ) x),
    MulChar.sum_one_eq_card_units, Fintype.card_eq_card_units_add_one (α:=F)]
  push_cast
  ring

omit [DecidableEq F] in
theorem nonzero_sum (hρ : ρ ≠ 1) {z : F} (hz : z ≠ 0) :
    ∑ u : F, ρ⁻¹ (-u) * ρ (z-u) = -1 := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ z hz)]
  have he (x : F) :
      ρ⁻¹ (-(z*x)) * ρ (z-z*x) = ρ⁻¹ (-1) * (ρ⁻¹ x * ρ (1-x)) := by
    rw [show -(z*x)=z*(-1)*x by ring, show z-z*x=z*(1-x) by ring,
       map_mul, map_mul, map_mul]
    conv_rhs => lhs; rw [← one_mul (ρ⁻¹ (-1)), ← cancel_unit ρ hz]
    ring
  simp_rw [Equiv.mulLeft₀_apply, he]
  rw [← mul_sum, ← jacobiSum, jacobiSum_comm, jacobiSum_nontrivial_inv hρ,
      mul_neg, cancel_unit _ (neg_ne_zero.mpr one_ne_zero)]

theorem translate_sum (hρ : ρ ≠ 1) (z : F) :
    ∑ u : F, ρ⁻¹ (-u) * ρ (z-u) = (if z=0 then (Fintype.card F : ℂ) else 0)-1 := by
  by_cases hz : z=0
  · simpa [hz] using zero_sum ρ
  · simpa [hz] using nonzero_sum hρ hz

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def direction (ρ : MulChar F ℂ) (Y : F → V) (u : F) :=
  ∑ z : F, ρ z • Y (z+u)

theorem recover (hρ : ρ ≠ 1) (Y : F → V) :
    (∑ u, ρ⁻¹ (-u) • direction ρ Y u) =
     (Fintype.card F : ℂ) • Y 0 - ∑ z, Y z := by
  have he (u : F) : direction ρ Y u = ∑ z : F, ρ (z-u) • Y z := by
    rw [← Equiv.sum_comp (Equiv.addRight u)]
    simp [direction]
  simp_rw [he, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, translate_sum hρ, sub_smul, ite_smul, zero_smul, one_smul]
  rw [sum_sub_distrib]
  simp

theorem stable_difference {Y : F → V} {W : Submodule ℂ V}
    (hρ : ρ ≠ 1) (h : ∀ u, direction ρ Y u ∈ W) :
    (Fintype.card F : ℂ) • Y 0 - ∑ z, Y z ∈ W := by
  rw [← recover hρ]
  exact W.sum_mem fun u _ => W.smul_mem _ (h u)

theorem character_span {Y : F → V} {W : Submodule ℂ V}
    (hρ : ρ ≠ 1) (h : ∀ u, direction ρ Y u ∈ W) (z : F) :
    Y z - Y 0 ∈ W := by
  let Z := fun v : F => Y (v+z)
  have hZ (u : F) : direction ρ Z u ∈ W := by
    simpa [direction, Z, add_assoc] using h (u+z)
  have h1 := stable_difference hρ hZ
  have h2 := stable_difference hρ h
  have he : ∑ v, Z v = ∑ v, Y v := Equiv.sum_comp (Equiv.addRight z) Y
  rw [he, show Z 0 = Y z by simp [Z]] at h1
  have hs := W.sub_mem h1 h2
  rw [sub_sub_sub_cancel_right, ← smul_sub] at hs
  have hc : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hc] using W.smul_mem (Fintype.card F : ℂ)⁻¹ hs

end QV.Transfer
