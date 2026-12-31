import CompGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace QV.Companions

open Finset Segments

variable {I J : Type} [Fintype I] [Fintype J]

def endpoint (s : Segments I) (a b : ℤ) :=
  (univ.filter fun i => s.l i = a ∧ s.r i = b).card

theorem difference_one (x y a b : ℤ) :
    (if x = a ∧ y = b then (1 : ℤ) else 0) =
      (if x ≤ a ∧ b ≤ y then 1 else 0) -
      (if x ≤ a-1 ∧ b ≤ y then 1 else 0) -
      (if x ≤ a ∧ b+1 ≤ y then 1 else 0) +
      (if x ≤ a-1 ∧ b+1 ≤ y then 1 else 0) := by
  split_ifs <;> omega

theorem recover_endpoint (s : Segments I) (a b : ℤ) :
    (endpoint s a b : ℤ) =
      (s.through a b).card - ((s.through (a-1) b).card : ℤ)
        - (s.through a (b+1)).card + (s.through (a-1) (b+1)).card := by
  have h := sum_congr (s₁ := (univ : Finset I)) rfl
    (fun i _ => difference_one (s.l i) (s.r i) a b)
  simp only [sum_sub_distrib, sum_add_distrib, sum_boole] at h
  exact h

/-- Multiplicity of every exact segment is forced by the multiplicity
function once no two intervals are linked. -/
theorem unique_generic (s : Segments I) (t : Segments J)
    (hs : s.unlinked) (ht : t.unlinked) (hc : ∀ z, s.count z = t.count z)
    (a b : ℤ) (h : a ≤ b) :
    endpoint s a b = endpoint t a b := by
  apply Int.ofNat_inj.mp
  have he := generic_ranks s t hs ht hc
  rw [recover_endpoint, recover_endpoint, he a b h, he (a-1) b (by omega),
    he a (b+1) (by omega), he (a-1) (b+1) (by omega)]

end QV.Companions
