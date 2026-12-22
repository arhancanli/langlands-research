import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-! Selecting a twisted-conjugation invariant union of components
with characters of the left regular representation. -/
noncomputable section
namespace QV.Projection

variable {G : Type*} [Group G]

def translate (θ : G ≃* G) (d g : G) : G := θ g * d⁻¹

theorem intertwines (θ : G ≃* G) (d u g : G) :
    translate θ d (u * g) = θ u * translate θ d g := by
  simp [translate, mul_assoc]

theorem translate_bijective (θ : G ≃* G) (d : G) :
    Function.Bijective (translate θ d) := by
  exact (θ.toEquiv.trans (Equiv.mulRight d⁻¹)).bijective

theorem entry_fixed (θ : G ≃* G) (d a g : G) :
    a * translate θ d g = g ↔ g⁻¹ * a * θ g = d := by
  unfold translate
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul, mul_assoc g⁻¹, inv_mul_eq_iff_eq_mul]

variable [DecidableEq G] [Fintype G]

def twistedMatrix (θ : G ≃* G) (d a : G) : Matrix G G ℚ :=
  Matrix.of fun i j => if a * translate θ d j = i then 1 else 0

theorem twisted_trace (θ : G ≃* G) (d a : G) :
    Matrix.trace (twistedMatrix θ d a) =
      ∑ g : G, if g⁻¹ * a * θ g = d then (1 : ℚ) else 0 := by
  simp [Matrix.trace, twistedMatrix, entry_fixed]

theorem indicator_count (θ : G ≃* G) (D : Finset G) (a : G) :
    ∑ d ∈ D, Matrix.trace (twistedMatrix θ d a) =
    ∑ g : G, if g⁻¹ * a * θ g ∈ D then (1 : ℚ) else 0 := by
  simp_rw [twisted_trace]
  rw [Finset.sum_comm]
  simp

theorem indicator_trace (θ : G ≃* G) (D : Finset G)
    (hD : ∀ a g : G, g⁻¹ * a * θ g ∈ D ↔ a ∈ D) (a : G) :
    (∑ d ∈ D, Matrix.trace (twistedMatrix θ d a)) / (Fintype.card G : ℚ) =
      if a ∈ D then (1 : ℚ) else 0 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [indicator_count]
  simp_rw [hD]
  by_cases h : a ∈ D <;> simp [h, hn]

end QV.Projection
