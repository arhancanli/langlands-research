import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace QV.Companions

open Finset

variable {G J K : Type} [Group G] [Fintype G] [Field K]

def inducedValue (f : G → K) (g : G) : K := ∑ x : G, f (x * g * x⁻¹)

theorem conjugated_pairing (f t : G → K)
    (hc : ∀ x g, t (x*g*x⁻¹) = t g) (x : G) :
    (∑ g, f (x*g*x⁻¹) * t g) = ∑ g, f g * t g := by
  change _ = ∑ g, (fun z => f z * t z) g
  rw [← Equiv.sum_comp (MulAut.conj x).toEquiv (fun z => f z * t z)]
  refine sum_congr rfl fun g _ => ?_
  change f (x*g*x⁻¹) * t g = f (x*g*x⁻¹) * t (x*g*x⁻¹)
  rw [hc]

theorem pair_induction (f t : G → K) (hc : ∀ x g, t (x*g*x⁻¹) = t g) :
    (∑ g, inducedValue f g * t g) =
      (Fintype.card G : K) * ∑ g, f g * t g := by
  unfold inducedValue
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [conjugated_pairing f t hc]
  simp

/-- The extended-by-zero functions include division by the subgroup orders.
This identity permits genuine negative integral induction coefficients. -/
theorem pair_brauer [Fintype J] (b : J → K) (f : J → G → K)
    (h : ∀ g, (1 : K) = ∑ j, b j * inducedValue (f j) g)
    (t : G → K) (hc : ∀ x g, t (x*g*x⁻¹) = t g) :
    (∑ g, t g) =
      (Fintype.card G : K) * ∑ j, b j * ∑ g, f j g * t g := by
  have he : ∀ g, t g = ∑ j, b j * (inducedValue (f j) g * t g) := by
    intro g
    calc
      t g = (∑ j, b j * inducedValue (f j) g) * t g := by rw [← h, one_mul]
      _ = _ := by rw [sum_mul]; simp_rw [mul_assoc]
  calc
    (∑ g, t g) = ∑ g, ∑ j, b j * (inducedValue (f j) g * t g) :=
      sum_congr rfl fun g _ => he g
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, pair_induction _ _ hc, mul_left_comm]

theorem global_norm [Fintype J] [CharZero K] (b : J → K) (f : J → G → K)
    (h : ∀ g, (1 : K) = ∑ j, b j * inducedValue (f j) g)
    (t : G → K) (hc : ∀ x g, t (x*g*x⁻¹) = t g)
    (d : J → K) (hd : ∀ j, d j = ∑ g, f j g * t g)
    (n : K) (hn : ∑ g, t g = (Fintype.card G : K) * n) :
    ∑ j, b j * d j = n := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card G : K) ≠ 0)
  simp_rw [hd]
  exact (pair_brauer b f h t hc).symm.trans hn

end QV.Companions
