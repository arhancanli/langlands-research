import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The sign cube and the obstruction from an Euler polynomial on the common
diagonal of the independent Mellin variables. -/
noncomputable section
open Finset Polynomial

namespace QV.Grid

variable {ι : Type*}

theorem flip_sign [DecidableEq ι] {H : Finset ι → ℂ}
    (step : ∀ (s : Finset ι) (v : ι), v ∉ s → H (insert v s) = -H s) (s : Finset ι) :
    H s = (-1 : ℂ) ^ s.card * H ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [step s v hv, ih, card_insert_of_notMem hv, pow_succ]
    ring

theorem reverse_sign [DecidableEq ι] [Fintype ι] (s : Finset ι) :
    (-1 : ℂ) ^ (sᶜ.card) = (-1 : ℂ) ^ Fintype.card ι * (-1 : ℂ) ^ s.card := by
  have hcard : Fintype.card ι + s.card = (sᶜ.card) + 2*s.card := by
    have := card_add_card_compl s
    omega
  rw [← pow_add, hcard, pow_add, pow_mul]
  norm_num

/-- M is the eigenvalue of the product of Euler operators under the Mellin
transform. X, Y are the two opposite horizontal derivatives with the height
weights included. L is the scalar coming from Whittaker uniqueness. -/
theorem scalar_step {X Y M L : ℂ} (m : ℕ) (hL : L ≠ 0) (hX : X ≠ 0)
    (he : L * X = M * (X - (-1:ℂ)^m * Y))
    (hw : L * X = (-1:ℂ)^(m+1) * ((-1:ℂ)^m * L * Y)) :
    (1 + (-1:ℂ)^m) * M = L := by
  have hsq : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by
    rw [← mul_pow]
    norm_num
  have hr : L * X = L * (-Y) := by
    rw [hw, pow_succ]
    linear_combination -L * Y * hsq
  have hxy : X = -Y := mul_left_cancel₀ hL hr
  apply mul_right_cancel₀ hX
  rw [he, ← neg_eq_iff_eq_neg.mpr hxy]
  ring

def mellinPoly [Fintype ι] (ν : ι → ℂ) : ℂ[X] :=
  ∏ j, ((X + 1) ^ 2 - C (ν j) ^ 2)

theorem mellin_eval [Fintype ι] (ν : ι → ℂ) (z : ℂ) :
    eval z (mellinPoly ν) = ∏ j, ((z+1)^2 - (ν j)^2) := by
  simp [mellinPoly, eval_prod]

theorem mellin_root [Fintype ι] (ν : ι → ℂ) (j : ι) :
    eval (ν j - 1) (mellinPoly ν) = 0 := by
  rw [mellin_eval]
  exact prod_eq_zero (mem_univ j) (by simp)

/-- For any degree and any nonempty finite set of places, no scalar other
than zero is compatible with the two transformed equations at infinitely
many distinct Mellin parameters. This includes even degree. -/
theorem force_zero [Fintype ι] [Nonempty ι] (ν : ι → ℂ) (m : ℕ) {L : ℂ} {s : Set ℂ}
    (hs : s.Infinite)
    (h : ∀ z ∈ s, ∃ x y : ℂ, x ≠ 0 ∧
      L * x = (∏ j, ((z+1)^2 - (ν j)^2)) * (x - (-1:ℂ)^m * y) ∧
      L * x = (-1:ℂ)^(m+1) * ((-1:ℂ)^m * L * y)) : L = 0 := by
  by_contra hL
  have he : C (1 + (-1:ℂ)^m) * mellinPoly ν = C L := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hs.mono fun z hz => ?_
    obtain ⟨x,y,hx,h1,h2⟩ := h z hz
    simpa only [Set.mem_ofPred_eq, eval_mul, eval_C, mellin_eval] using
      scalar_step m hL hx h1 h2
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hr := congrArg (eval (ν j - 1)) he
  rw [eval_mul, mellin_root, mul_zero, eval_C] at hr
  exact hL hr.symm

end QV.Grid
