import PolarIntegral

noncomputable section
namespace QV.Polar

open MeasureTheory Module Representation
open scoped ComplexConjugate

variable {G V W : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

omit [MeasurableSpace G] [MeasurableMul G] in
theorem ad_character (h : ∀ g, ρ.character g⁻¹ = conj (ρ.character g)) (g : G) :
    (ρ.linHom ρ).character g = ((‖ρ.character g‖ ^ 2 : ℝ) : ℂ) := by
  rw [char_linHom, h, mul_comm, Complex.mul_conj, Complex.sq_norm]

theorem end_moment (h : CoeffInt μ (ρ.linHom ρ))
    (hu : ∀ g, ρ.character g⁻¹ = conj (ρ.character g)) :
    (∫ g, ((‖ρ.character g‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      (finrank ℂ (ρ.IntertwiningMap ρ) : ℂ) := by
  simp_rw [← ad_character hu, character_integral h,
    (invariantsEquivIntertwiningMap ρ ρ).finrank_eq]

theorem remove_power {a b z w : ℂ} {d : ℕ} (hd : d ≠ 0)
    (ha : ‖a‖ = ‖b‖) (hne : a ≠ 0) (he : a * z ^ d = b * w ^ d) :
    ‖z‖ = ‖w‖ := by
  have h := congrArg Norm.norm he
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← ha] at h
  exact (pow_left_inj₀ (norm_nonneg z) (norm_nonneg w) hd).mp
    (mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) h)

theorem end_dimension_transfer (hρ : CoeffInt μ (ρ.linHom ρ))
    (hσ : CoeffInt μ (σ.linHom σ))
    (uρ : ∀ g, ρ.character g⁻¹ = conj (ρ.character g))
    (uσ : ∀ g, σ.character g⁻¹ = conj (σ.character g))
    {a b : G → ℂ} {d : ℕ} (hd : d ≠ 0)
    (hab : ∀ g, ‖a g‖ = ‖b g‖) (ha : ∀ g, a g ≠ 0)
    (he : ∀ g, a g * ρ.character g ^ d = b g * σ.character g ^ d) :
    finrank ℂ (ρ.IntertwiningMap ρ) = finrank ℂ (σ.IntertwiningMap σ) := by
  have eq (g : G) := remove_power hd (hab g) (ha g) (he g)
  apply Nat.cast_injective (R := ℂ)
  rw [← end_moment hρ uρ, ← end_moment hσ uσ]
  simp_rw [eq]

theorem square_dimension_transfer (hρ : CoeffInt μ (ρ.linHom ρ))
    (hσ : CoeffInt μ (σ.linHom σ))
    (uρ : ∀ g, ρ.character g⁻¹ = conj (ρ.character g))
    (uσ : ∀ g, σ.character g⁻¹ = conj (σ.character g))
    {a b : G → ℂ} (hab : ∀ g, ‖a g‖ = ‖b g‖) (ha : ∀ g, a g ≠ 0)
    (he : ∀ g, a g * (ρ.tprod ρ).character g = b g * (σ.tprod σ).character g) :
    finrank ℂ (ρ.IntertwiningMap ρ) = finrank ℂ (σ.IntertwiningMap σ) := by
  apply end_dimension_transfer hρ hσ uρ uσ (d := 2) (by decide) hab ha
  simpa only [char_tensor, Pi.mul_apply, pow_two] using he

end QV.Polar
