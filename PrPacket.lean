import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

/-! Cancellation in the principal spectral projector over the function
field of the torus. The resulting expression can then be restricted to
points at which an individual rational summand has a pole. -/
noncomputable section
namespace QV.Principal
open Finset

variable {E W K : Type*} [Field K]

theorem packet_term (s : Finset E) (p : E → Prop) [DecidablePred p]
    (u v f : E → K) (hv : ∀ e ∈ s, v e ≠ 0) :
    ((∏ e ∈ s with ¬p e, u e) * ∏ e ∈ s with p e, v e) *
      (∏ e ∈ s with p e, (u e / v e) * f e) =
      (∏ e ∈ s, u e) * ∏ e ∈ s with p e, f e := by
  have hn : (∏ e ∈ s with p e, v e) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun e he => hv e (mem_filter.mp he).1)
  rw [prod_mul_distrib, prod_div_distrib, ← mul_assoc, mul_assoc
      (∏ e ∈ s with ¬p e, u e), mul_div_cancel₀ _ hn, mul_comm
      (∏ e ∈ s with ¬p e, u e), prod_filter_mul_prod_filter_not]

theorem packet_sum (s : Finset E) (t : Finset W)
    (p : W → E → Prop) [∀ w, DecidablePred (p w)]
    (u v f : E → K) (hv : ∀ e ∈ s, v e ≠ 0) :
    (∑ w ∈ t, ((∏ e ∈ s with ¬p w e, u e) * ∏ e ∈ s with p w e, v e) *
      (∏ e ∈ s with p w e, (u e / v e) * f e)) =
      (∏ e ∈ s, u e) * ∑ w ∈ t, ∏ e ∈ s with p w e, f e := by
  rw [mul_sum]
  exact sum_congr rfl (fun w _ => packet_term s (p w) u v f hv)

/-- Nonvanishing after restriction requires only the unshifted factors
and the scalar of the genus-zero projector. -/
theorem packet_value {A : Type*} [CommRing A] (s : Finset E)
    (u : E → A) (P c : A) (id : P = (∏ e ∈ s, u e) * c)
    (ev : A →+* K) (hu : ∀ e ∈ s, ev (u e) ≠ 0) (hc : ev c ≠ 0) :
    ev P ≠ 0 := by
  rw [id, map_mul, map_prod]
  exact mul_ne_zero (prod_ne_zero_iff.mpr hu) hc

end QV.Principal
