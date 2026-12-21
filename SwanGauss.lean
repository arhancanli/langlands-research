import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.BigOperators.Module

/-! Primitive Gauss sums over arbitrary finite commutative rings.
The condition needed on a character is stated in terms of stabilizers.
On a local quotient of length k ≥ 2 a single unit in the last nonzero
congruence subgroup witnesses it for all nonunits. -/

noncomputable section
namespace QV.Swan

open AddChar Finset

variable {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ)

def detects (χ : MulChar R ℂ) : Prop :=
  ∀ b : R, ¬IsUnit b → ∃ u : Rˣ, b * u.val = b ∧ χ u.val ≠ 1

theorem vanishes_nonunit (hχ : detects χ) (b : R) (hb : ¬IsUnit b) :
    gaussSum χ (ψ.mulShift b) = 0 := by
  obtain ⟨u, hu, hn⟩ := hχ b hb
  have e := gaussSum_mulShift χ (ψ.mulShift b) u
  have hshift : (ψ.mulShift b).mulShift u.val = ψ.mulShift b := by
    ext x
    simp only [mulShift_apply, ← mul_assoc, hu]
  rw [hshift] at e
  by_contra h
  exact hn <| mul_right_cancel₀ h <| e.trans (one_mul _).symm

theorem all_shifts (hχ : detects χ) (b : R) :
    gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ := by
  by_cases hb : IsUnit b
  · exact gaussSum_mulShift_eq χ ψ hb.unit
  · rw [vanishes_nonunit χ ψ hχ _ hb, MulChar.map_nonunit χ⁻¹ hb, zero_mul]

theorem gauss_inversion (hψ : ψ.IsPrimitive) :
    ∑ b : R, gaussSum χ (ψ.mulShift b) * ψ (-b) = Fintype.card R := by
  classical
  simp only [gaussSum, mulShift_apply, sum_mul, mul_assoc, ← map_add_eq_mul]
  rw [sum_comm]
  have h : ∀ x b : R, b*x + -b = b*(x-1) := fun x b => by ring
  simp_rw [h, ← mul_sum, sum_mulShift _ hψ, sub_eq_zero]
  simp

theorem gauss_product (hχ : detects χ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R := by
  rw [← gauss_inversion χ ψ hψ]
  simp only [all_shifts χ ψ hχ]
  conv_lhs => rhs; unfold gaussSum
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [AddChar.inv_apply, mul_comm (χ⁻¹ b) (gaussSum χ ψ), mul_assoc]

theorem gauss_nonvanishing (hχ : detects χ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ≠ 0 := by
  intro h
  have e := gauss_product χ ψ hχ hψ
  rw [h, zero_mul] at e
  exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R))) e.symm


omit [Fintype R] in
theorem last_layer (u : Rˣ) (h : ∀ b : R, ¬IsUnit b → b*(u.val-1) = 0)
    (hu : χ u.val ≠ 1) : detects χ := by
  intro b hb
  refine ⟨u, ?_, hu⟩
  simpa [mul_sub, sub_eq_zero] using h b hb

theorem shell_sum (ω : Rˣ → ℂ) :
    (∑ z : R, χ z • (fun u : Rˣ => ω u * ψ (z * u.val))) =
      gaussSum χ ψ • (fun u : Rˣ => ω u * χ⁻¹ u.val) := by
  funext u
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_comm (gaussSum χ ψ),
    ← gaussSum_mulShift_eq]
  simp only [Pi.smul_apply, smul_eq_mul, gaussSum, mulShift_apply, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_comm z u.val]
  ring

theorem shell_projection {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : (Rˣ → ℂ) →ₗ[ℂ] V) (ω : Rˣ → ℂ)
    (hχ : detects χ) (hψ : ψ.IsPrimitive)
    (h : ∀ z : Rˣ, L (fun u : Rˣ => ω u * ψ (z.val * u.val)) = 0) :
    L (fun u : Rˣ => ω u * χ⁻¹ u.val) = 0 := by
  have eq := congrArg L (shell_sum χ ψ ω)
  rw [map_sum, map_smul] at eq
  rw [sum_eq_zero] at eq
  · exact (smul_eq_zero.mp eq.symm).resolve_left (gauss_nonvanishing χ ψ hχ hψ)
  intro z _
  rw [map_smul]
  by_cases hz : IsUnit z
  · obtain ⟨a, rfl⟩ := hz
    rw [h a, smul_zero]
  · rw [χ.map_nonunit hz, zero_smul]

end QV.Swan
