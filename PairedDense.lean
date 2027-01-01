import PairedTrace
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

noncomputable section
namespace QV.Paired

open Matrix IsLocalRing

variable {R A ι : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
    [Fintype ι] [DecidableEq ι]

theorem residual_zero (M : Matrix ι ι R) (h : (residue R).mapMatrix M = 0) :
    M ∈ maximalIdeal R • (⊤ : Submodule R (Matrix ι ι R)) := by
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have hij : M i j ∈ maximalIdeal R :=
    (residue_eq_zero_iff _).mp (congrArg (fun m : Matrix ι ι (ResidueField R) => m i j) h)
  simpa using Submodule.smul_mem_smul hij
    (show (single i j (1 : R)) ∈ (⊤ : Submodule R (Matrix ι ι R)) from Submodule.mem_top)

/-- Fullness only needs to be checked in the residual matrix algebra. -/
theorem full_lift (f : A →ₐ[R] Matrix ι ι R)
    (h : Function.Surjective (fun a => (residue R).mapMatrix (f a))) :
    Function.Surjective f := by
  apply f.toLinearMap.surjective_of_surjective_comp_mkQ (maximalIdeal R)
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  intro x
  obtain ⟨M,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a,ha⟩ := h ((residue R).mapMatrix M)
  refine ⟨a,(Submodule.Quotient.eq _).mpr (residual_zero (f a - M) ?_)⟩
  rw [map_sub]
  exact sub_eq_zero.mpr ha

theorem traces_determine (o : ι) (f g : A →ₐ[R] Matrix ι ι R)
    (full : Function.Surjective (fun a => (residue R).mapMatrix (f a)))
    (traces : ∀ a, trace (f a) = trace (g a))
    (same : ∀ a, (residue R).mapMatrix (g a) = (residue R).mapMatrix (f a)) :
    ∃ P : Matrix ι ι R, IsUnit P ∧ (residue R).mapMatrix P = 1 ∧
      ∀ a, g a * P = P * f a := by
  refine strict_equivalence o f g (full_lift f full) (full_lift g ?_) traces ?_
  · simpa only [same] using full
  · intro a i j
    exact congrArg (fun m : Matrix ι ι (ResidueField R) => m i j) (same a)

end QV.Paired
