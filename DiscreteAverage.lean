import DiscreteRestriction
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Units

/-! Three finite averaging calculations for chamber transfer. -/

namespace QV.Discrete
open Finset
variable {G K : Type*} [Group G] [Fintype G] [Field K] [MulSemiringAction G K]

/-- The average after removal of a common rational factor. -/
theorem normalized_sum {I : Type*} [Fintype I] (E p : I → K)
    (b : K) (hb : b ≠ 0) (χ : G → K) (hbχ : ∀ g, g • b = b * χ g) :
    (∑ g : G, packet E p g) / b =
      ∑ g : G, χ g * packet (fun i => E i / b) p g := by
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun g _ => ?_
  unfold packet
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : E i * p i = b * (E i / b * p i) := by rw [← mul_assoc,mul_div_cancel₀ _ hb]
  rw [← div_eq_mul_inv,he,MulSemiringAction.smul_mul,hbχ,mul_assoc b,mul_div_cancel_left₀ _ hb]

theorem invariant_sum {I : Type*} [Fintype I] (E p : I → K) (h : G) :
    h • (∑ g : G, packet E p g) = ∑ g : G, packet E p g := by
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp [packet,smul_sum,mul_smul]

/-- On a maximal orbit the tangent determinant cancels before the Weyl sum.
The determinant of the moving half is assumed invariant, as proved separately
in the text using perfect duality. -/
theorem orbit_average (G : Type*) [Group G] [Fintype G] [MulSemiringAction G K]
    (N W T p : K) (hT : T ≠ 0)
    (hN : ∀ g : G, g • N = N) (hW : ∀ g : G, g • W = W)
    (hp : ∀ g : G, g • p = p) :
    ∑ g : G, g • (N * W / T * (T * p)) = (Fintype.card G : K) * (N * W * p) := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hT,MulSemiringAction.smul_mul,
    MulSemiringAction.smul_mul,hN,hW,hp]

end QV.Discrete
