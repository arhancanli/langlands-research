import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MellinTransform
import Mathlib.LinearAlgebra.Vandermonde

/-! High-order sampling on a ray. The same Vandermonde argument also
    separates the radial degree and the angular modes. -/

noncomputable section
open Asymptotics Filter Matrix Set
open scoped Topology

namespace QV.Angular

theorem sumO {ι X : Type*} [Fintype ι] {l : Filter X} {g : X → ℝ}
    {a : ι → X → ℂ} (ha : ∀ i, a i =O[l] g) :
    (fun r => ∑ i, a i r) =O[l] g := by
  have h : (∑ i, a i) =O[l] g := IsBigO.sum (fun i _ => ha i)
  exact h.congr_left fun r => Finset.sum_apply r _ _

def evalAt {n : ℕ} (z : ℂ) (a : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, z ^ (j : ℕ) * a j

/-- Simultaneous coefficient estimates at a fixed set of distinct complex nodes. -/
theorem recover {X : Type*} {n : ℕ} {l : Filter X} {g : X → ℝ}
    {z : Fin n → ℂ} (hz : Function.Injective z) (a : X → Fin n → ℂ)
    (h : ∀ i, (fun r => evalAt (z i) (a r)) =O[l] g) (j : Fin n) :
    (fun r => a r j) =O[l] g := by
  let V := vandermonde z
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz)
  have he : ∀ r, V⁻¹ *ᵥ V *ᵥ a r = a r := by
    intro r
    rw [mulVec_mulVec, nonsing_inv_mul V hu, one_mulVec]
  have hsum := sumO (a := fun i r => V⁻¹ j i * evalAt (z i) (a r))
    (fun i => (h i).const_mul_left (V⁻¹ j i))
  exact hsum.congr_left (fun r => congrFun (he r) j)

theorem evalO {X : Type*} {n : ℕ} {l : Filter X} {g : X → ℝ} {a : X → Fin n → ℂ}
    (ha : ∀ i, (fun r => a r i) =O[l] g) {z : X → ℂ} {L : ℝ}
    (hz : ∀ᶠ r in l, ‖z r‖ ≤ L) :
    (fun r => evalAt (z r) (a r)) =O[l] g := by
  refine sumO (a := fun (i : Fin n) r => (z r) ^ (i : ℕ) * a r i) fun i => ?_
  have hh : (fun r => (z r) ^ (i : ℕ)) =O[l] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (L ^ (i : ℕ))
    filter_upwards [hz] with r hr
    rw [norm_pow, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hr _
  simpa only [one_mul] using hh.mul (ha i)

def tcoeff (n : ℕ) (L : ℝ) (f : ℝ → ℂ) (i : Fin (n+1)) : ℂ :=
  ((i.val.factorial : ℂ)⁻¹) * iteratedDerivWithin i.val f (Icc 0 L) 0

theorem taylor_eval (n : ℕ) (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    taylorWithinEval f n (Icc 0 L) 0 x = evalAt x (tcoeff n L f) := by
  rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  unfold evalAt
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_zero, tcoeff, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  ring

/-- Taylor on a bounded interval in the ray coordinate, allowing an arbitrary moving
    evaluation point inside it. -/
theorem remainderO {X : Type*} {l : Filter X} {g : X → ℝ}
    {f : X → ℝ → ℂ} {n : ℕ} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ᶠ r in l, ContDiffOn ℝ (n+1) (f r) (Icc 0 L) ∧
      ∀ y ∈ Icc 0 L, ‖iteratedDerivWithin (n+1) (f r) (Icc 0 L) y‖ ≤ C * ‖g r‖)
    {x : X → ℝ} (hx : ∀ᶠ r in l, x r ∈ Icc 0 L) :
    (fun r => f r (x r) - evalAt (x r) (tcoeff n L (f r))) =O[l] g := by
  apply IsBigO.of_bound (C * L^(n+1) / n.factorial)
  filter_upwards [hf, hx] with r hr hxr
  rw [← taylor_eval]
  refine (taylor_mean_remainder_bound hL hr.1 hxr hr.2).trans ?_
  rw [sub_zero, div_mul_eq_mul_div, mul_right_comm C (L^(n+1))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxr.1 hxr.2 _) (by positivity)) (by positivity)

/-- If a smooth family vanishes on n+1 fixed nodes of the translated ray and
    its derivative of order n+1 is O(g), then its values anywhere in the interval
    are O(g). The interval and the nodes are independent of the scale. -/
theorem gridO {X : Type*} {l : Filter X} {g : X → ℝ}
    {f : X → ℝ → ℂ} {n : ℕ} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ᶠ r in l, ContDiffOn ℝ (n+1) (f r) (Icc 0 L) ∧
      ∀ y ∈ Icc 0 L, ‖iteratedDerivWithin (n+1) (f r) (Icc 0 L) y‖ ≤ C * ‖g r‖)
    {nodes : Fin (n+1) → ℝ} (hi : Function.Injective nodes)
    (hn : ∀ i, nodes i ∈ Icc 0 L)
    (hz : ∀ i, ∀ᶠ r in l, f r (nodes i) = 0)
    {x : X → ℝ} (hx : ∀ᶠ r in l, x r ∈ Icc 0 L) :
    (fun r => f r (x r)) =O[l] g := by
  have ha : ∀ j, (fun r => tcoeff n L (f r) j) =O[l] g := by
    refine recover (Complex.ofReal_injective.comp hi) (fun r => tcoeff n L (f r)) ?_
    intro i
    have h := remainderO hL hC hf (x := fun _ => nodes i) (Eventually.of_forall fun _ => hn i)
    refine h.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hz i] with r hr
    simp [hr]
  have hx' : ∀ᶠ r in l, ‖(x r : ℂ)‖ ≤ L := by
    filter_upwards [hx] with r hr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  exact ((remainderO hL hC hf hx).add (evalO (a := fun r => tcoeff n L (f r)) ha hx')).congr_left
    (fun _ => sub_add_cancel _ _)

end QV.Angular
