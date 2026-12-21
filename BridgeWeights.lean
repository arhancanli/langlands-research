import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Doubled weights for one string and for arbitrary finite sums of strings.
Rank contributions are written in the defining representation. -/
noncomputable section
namespace QV.Bridge
open Finset

def mass (n : ℕ) : ℝ := ((n : ℝ)^3 - n) / 3

theorem shifted_square (n : ℕ) (b : ℝ) :
    (∑ j ∈ range n, (b + 1 - (n : ℝ) + 2 * j)^2) =
      (n : ℝ) * b^2 + mass n := by
  induction n generalizing b with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ]
    have hs : (∑ j ∈ range n, (b + 1 - ((n + 1 : ℕ) : ℝ) + 2 * j)^2) =
         (n : ℝ) * (b-1)^2 + mass n := by
      rw [← ih]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hs]
    unfold mass
    push_cast
    ring

theorem index_sum (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)) = n * ((n : ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem rank_formula (n : ℕ) :
    (∑ r ∈ range n, 2 * (r : ℝ) * ((n : ℝ) - r)) = mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ r : ℕ, 2 * (r : ℝ) * ((n : ℝ)+1 - r) =
      2 * (r : ℝ) * (n - (r : ℝ)) + 2 * r from fun r => by ring]
    rw [sum_add_distrib, ih, ← mul_sum, index_sum]
    unfold mass
    push_cast
    ring

def powerRank (d r : ℕ) : ℝ := if r < d then (d : ℝ) - r else 0

theorem sum_ranks (d N : ℕ) (h : d ≤ N) :
    mass d = ∑ r ∈ range N, 2 * (r : ℝ) * powerRank d r := by
  rw [← rank_formula]
  have hn : range d ⊆ range N := range_mono h
  rw [← sum_subset hn (f := fun (r : ℕ) => 2 * (r : ℝ) * powerRank d r)]
  · exact sum_congr rfl fun i hi => by simp [powerRank,mem_range.mp hi]
  · intro i _ hi
    simp [powerRank, mt mem_range.mpr hi]

theorem jordan_mass {I : Type*} [Fintype I] (d : I → ℕ) (N : ℕ) (h : ∀ i, d i ≤ N) :
    (∑ i, mass (d i)) = ∑ r ∈ range N, 2 * (r : ℝ) * ∑ i, powerRank (d i) r := by
  simp_rw [show ∀ i, mass (d i) = ∑ r ∈ range N, 2 * (r : ℝ) * powerRank (d i) r from
    fun i => sum_ranks _ _ (h i)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem rank_separation {I J : Type*} [Fintype I] [Fintype J]
    (d : I → ℕ) (e : J → ℕ) (b : J → ℝ) (N : ℕ)
    (hd : ∀ i, d i ≤ N) (he : ∀ j, e j ≤ N) (hp : ∀ j, 0 < e j)
    (hdom : ∀ r < N, (∑ i, powerRank (d i) r) ≤ ∑ j, powerRank (e j) r)
    (heq : (∑ i, mass (d i)) = ∑ j, (∑ k ∈ range (e j),
        (b j + 1 - (e j : ℝ) + 2 * k)^2)) :
    (∀ j, b j = 0) ∧ ∀ r, 0 < r → r < N →
       (∑ i, powerRank (d i) r) = ∑ j, powerRank (e j) r := by
  have hle : (∑ i, mass (d i)) ≤ ∑ j, mass (e j) := by
    rw [jordan_mass d N hd, jordan_mass e N he]
    exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hdom r (mem_range.mp hr))
      (by positivity)
  simp_rw [shifted_square] at heq
  rw [sum_add_distrib] at heq
  have hn : ∀ j : J, 0 ≤ (e j : ℝ) * (b j)^2 := fun j => by positivity
  have hs : (∑ j, (e j : ℝ) * (b j)^2) = 0 := by
    have h0 := sum_nonneg (s := (univ : Finset J)) (fun j _ => hn j)
    linarith
  constructor
  · intro j
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs j (mem_univ _)
    have hj : (0 : ℝ) < e j := by exact_mod_cast hp j
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hj.ne')
  · intro r hr hN
    by_contra h
    have ht : (∑ i, mass (d i)) < ∑ j, mass (e j) := by
      rw [jordan_mass d N hd, jordan_mass e N he]
      refine sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (hdom a (mem_range.mp ha))
        (by positivity)) ⟨r, mem_range.mpr hN, ?_⟩
      exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (hdom _ hN) h) (by positivity)
    linarith

end QV.Bridge
end
