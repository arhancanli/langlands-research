import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Local cotangent surjectivity, and specializing a split projection.
For the chamber model the projection is the finite Reynolds average. -/
noncomputable section
namespace QV.Cyclic
open Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem pullback_maximal (J m : Ideal R) (hle : J ≤ m) (fg : m.FG)
    (hj : m ≤ Ideal.jacobson ⊥) (cot : m ≤ J ⊔ m * m) : J = m :=
  le_antisymm hle (Submodule.le_of_le_smul_of_le_jacobson_bot fg hj cot)

abbrev Fiber (I : Ideal R) (V : Type*) [AddCommGroup V] [Module R V] :=
  V ⧸ (I • (⊤ : Submodule R V))

def onFiber (I : Ideal R) (f : M →ₗ[R] N) : Fiber I M →ₗ[R] Fiber I N :=
  Submodule.mapQ _ _ f (by
    apply Submodule.map_le_iff_le_comap.mp
    rw [Submodule.map_smul'']
    exact smul_mono_right I le_top)

theorem onFiber_mk (I : Ideal R) (f : M →ₗ[R] N) (x : M) :
    onFiber I f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

theorem onFiber_comp (I : Ideal R) (j : M →ₗ[R] N) (p : N →ₗ[R] M)
    (y : Fiber I N) :
    onFiber I (j.comp p) y = onFiber I j (onFiber I p y) := by
  refine Submodule.Quotient.induction_on _ y fun x => ?_
  rfl

theorem onFiber_retraction (I : Ideal R) (j : M →ₗ[R] N) (p : N →ₗ[R] M)
    (h : ∀ x, p (j x) = x) : Function.LeftInverse (onFiber I p) (onFiber I j) := by
  intro x
  refine Submodule.Quotient.induction_on _ x fun y => ?_
  rw [onFiber_mk, onFiber_mk, h]

/-- After quotienting by an arbitrary ideal the specialized inclusion still
identifies the source with the fixed vectors of the specialized projector. -/
theorem specialize_projection (I : Ideal R) (j : M →ₗ[R] N) (p : N →ₗ[R] M)
    (h : ∀ x, p (j x) = x) :
    Function.Injective (onFiber I j) ∧
    ∀ y : Fiber I N, (∃ x, onFiber I j x = y) ↔ onFiber I (j.comp p) y = y := by
  have e := onFiber_retraction I j p h
  refine ⟨e.injective, ?_⟩
  intro y
  rw [onFiber_comp]
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg (onFiber I j) (e x)
  · intro he
    exact ⟨_, he⟩

end QV.Cyclic
