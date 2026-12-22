import PolarMoments
import PolarSplitting

noncomputable section
namespace QV.Polar

open MeasureTheory Module Representation
open scoped ComplexConjugate
variable {G V W : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

theorem haar_fixed_lift (h : CoeffInt μ ρ) : LiftsFixed ρ := by
  intro D x hx
  refine ⟨haarMap h x, (haarMap_proj h).map_mem x, ?_⟩
  let q := D.toSubmodule.mkQ
  have eq (g : G) : q (ρ g x) = q x := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero D.toSubmodule).mpr (hx g)
  suffices q (haarMap h x) = q x by
    apply (Submodule.Quotient.mk_eq_zero D.toSubmodule).mp
    change q (haarMap h x - x) = 0
    rw [map_sub, this, sub_self]
  let b := Module.finBasis ℂ (V ⧸ D.toSubmodule)
  refine b.ext_elem fun i => ?_
  change ((b.coord i).comp q) (haarMap h x) = b.coord i (q x)
  rw [eval_haarMap]
  simp only [LinearMap.comp_apply, eq, integral_const, probReal_univ, one_smul]

theorem haar_schur [Nontrivial V] (h : CoeffInt μ (ρ.linHom ρ)) :
    ρ.IsIrreducible ↔ finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  constructor
  · intro hρ
    exact IsIrreducible.finrank_intertwiningMap_self ρ
  · intro hρ
    exact simple_of_ad (haar_fixed_lift h)
      ((invariantsEquivIntertwiningMap ρ ρ).finrank_eq.trans hρ)

theorem tensor_test [Nontrivial V] [Nontrivial W]
    (hρ : CoeffInt μ (ρ.linHom ρ)) (hσ : CoeffInt μ (σ.linHom σ))
    (uρ : ∀ g, ρ.character g⁻¹ = conj (ρ.character g))
    (uσ : ∀ g, σ.character g⁻¹ = conj (σ.character g))
    {a b : G → ℂ} {d : ℕ} (hd : d ≠ 0)
    (hab : ∀ g, ‖a g‖ = ‖b g‖) (ha : ∀ g, a g ≠ 0)
    (he : ∀ g, a g * ρ.character g ^ d = b g * σ.character g ^ d) :
    ρ.IsIrreducible ↔ σ.IsIrreducible := by
  rw [haar_schur hρ, haar_schur hσ, end_dimension_transfer hρ hσ uρ uσ hd hab ha he]

theorem tensor_square_test [Nontrivial V] [Nontrivial W]
    (hρ : CoeffInt μ (ρ.linHom ρ)) (hσ : CoeffInt μ (σ.linHom σ))
    (uρ : ∀ g, ρ.character g⁻¹ = conj (ρ.character g))
    (uσ : ∀ g, σ.character g⁻¹ = conj (σ.character g))
    {a b : G → ℂ} (hab : ∀ g, ‖a g‖ = ‖b g‖) (ha : ∀ g, a g ≠ 0)
    (he : ∀ g, a g * (ρ.tprod ρ).character g = b g * (σ.tprod σ).character g) :
    ρ.IsIrreducible ↔ σ.IsIrreducible := by
  rw [haar_schur hρ, haar_schur hσ, square_dimension_transfer hρ hσ uρ uσ hab ha he]

end QV.Polar
