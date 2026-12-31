import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.GroupAction.FixedPoints

noncomputable section
namespace QV.Companions

open Finset MulAction Module

variable {G X K V W : Type} [Group G] [MulAction G X] [Fintype X]
  [Field K] [AddCommGroup V] [Module K V]

/-- Conjugation permutes the projectors onto the simple summands.
The trace on the commutant is exactly the number of fixed summands. -/
theorem projector_trace (b : Basis X K V) (T : V →ₗ[K] V) (g : G)
    [Fintype (fixedBy X g)] (h : ∀ i, T (b i) = b (g • i)) :
    LinearMap.trace K V T = (Fintype.card (fixedBy X g) : K) := by
  classical
  simp only [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, h, Basis.repr_self, Finsupp.single_apply]
  have he : Fintype.card (fixedBy X g) = Fintype.card {i : X // g • i = i} :=
    Fintype.card_congr (Equiv.refl _)
  rw [he, sum_boole, Fintype.card_subtype]

variable [Fintype G] [∀ g : G, Fintype (fixedBy X g)] [Invertible (Nat.card G : K)]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The local term of the reciprocity pairing, expressed using the
permuted basis of the commutant and the inducing representation. -/
theorem local_pairing (b : Basis X K V)
    (ρ : Representation K G W) (σ : Representation K G V)
    (h : ∀ g i, σ g (b i) = b (g • i)) :
    (finrank K (Representation.IntertwiningMap ρ σ) : K) =
      (Nat.card G : K)⁻¹ * ∑ g : G, ρ.character g⁻¹ * (Fintype.card (fixedBy X g) : K) := by
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [mul_comm, ← projector_trace b (σ g) g (h g)]
  rfl

end QV.Companions
