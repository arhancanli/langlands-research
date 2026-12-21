import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The localized chamber module and its fiber. Here the ring may be
arbitrary provided it embeds in the given fraction field. -/
noncomputable section
namespace QV.Cyclic
open Submodule

variable {R F I : Type*} [CommRing R] [Field F] [Algebra R F]

theorem clear_iff (d x : F) (hd : d ≠ 0) :
    x ∈ (R ∙ d⁻¹) ↔ ∃ y : R, algebraMap R F y = d * x := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [Algebra.smul_def, mul_comm d, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [Algebra.smul_def, hy, mul_comm d, mul_assoc, mul_inv_cancel₀ hd, mul_one]⟩

theorem common_pole (g : I → F) (d : F) (hd : d ≠ 0)
    (reg : ∀ i, ∃ y : R, algebraMap R F y = d * g i)
    (attain : ∃ i, ∃ u : R, IsUnit u ∧ algebraMap R F u = d * g i) :
    Submodule.span R (Set.range g) = R ∙ d⁻¹ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (clear_iff d (g i) hd).mpr (reg i)
  · obtain ⟨i, u, hu, eq⟩ := attain
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have he : v • g i = d⁻¹ := by
      apply mul_left_cancel₀ hd
      rw [Algebra.smul_def, mul_left_comm, ← eq, ← map_mul, hv, map_one, mul_inv_cancel₀ hd]
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rw [← he]
    exact Submodule.smul_mem _ v (Submodule.subset_span (Set.mem_range_self i))

theorem quotient_of_line {M : Type*} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (m : Ideal R) :
    Nonempty ((M ⧸ (m • (⊤ : Submodule R M))) ≃ₗ[R] (R ⧸ m)) := by
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  change m * (⊤ : Ideal R) = m
  exact Ideal.mul_top _

/-- The quotient is the actual residue module, with no extra infinitesimal
directions. This statement also works for higher powers of the ideal. -/
theorem chamber_quotient [IsDomain R] [IsFractionRing R F]
    (g : I → F) (d : F) (hd : d ≠ 0)
    (reg : ∀ i, ∃ y : R, algebraMap R F y = d * g i)
    (attain : ∃ i, ∃ u : R, IsUnit u ∧ algebraMap R F u = d * g i)
    (m : Ideal R) :
    let J := Submodule.span R (Set.range g)
    Nonempty ((J ⧸ (m • (⊤ : Submodule R J))) ≃ₗ[R] (R ⧸ m)) := by
  rw [common_pole g d hd reg attain]
  exact quotient_of_line (LinearEquiv.coord R F d⁻¹ (inv_ne_zero hd)) m

end QV.Cyclic
