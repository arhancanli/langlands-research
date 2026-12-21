import BreakCubic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.GaussSum

/-! Exact finite sums over the cubic extension. The functions w include the
arbitrary residue character, the trace on a chosen lift, and common factors. -/

noncomputable section
namespace QV.Breaks
open AddChar ZMod Finset

def lowSum (w : k → ℂ) (e : k) :=
  ∑ r : k, w r * ∑ a : k, ∑ b : k, stdAddChar (3*r*b - exponent e a b)

def normLevel (a b c : k) := 3*c + a^3 - 3*a*b

def highSum (w : k → ℂ) (j e : k) :=
  ∑ r : k, w r * ∑ a : k, ∑ b : k, ∑ c : k,
    stdAddChar (3*r*c - exponent e a b - j*normLevel a b c)

theorem affine_sum (x y : k) :
    (∑ a : k, stdAddChar (a*x+y)) =
      if x = 0 then 7 * stdAddChar y else 0 := by
  simp only [map_add_eq_mul, ← sum_mul, sum_mulShift _ (isPrimitive_stdAddChar _)]
  split <;> simp [ZMod.card]

theorem low_collapse (w : k → ℂ) (e : k) :
    lowSum w e = w 1 * ∑ a : k, 7 * stdAddChar (3*(4*a^2-e*a)) := by
  have h (a b r : k) : 3*r*b - exponent e a b =
      b * (3*(r-1)) + 3*(4*a^2-e*a) := by unfold exponent; ring
  have h3 : (3:k) ≠ 0 := by decide
  simp only [lowSum, h, affine_sum, mul_eq_zero, h3, false_or, sub_eq_zero]
  rw [sum_eq_single 1]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

theorem all_low (w : k → ℂ) (e : k) : lowSum w e = lowSum w (-e) := by
  rw [low_collapse, low_collapse]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg k) _ _ (fun a => by simp)

def constantTerm (j e a : k) := 3*(4*a^2-e*a) - j*a^3

theorem high_phase (r j e a b c : k) :
    3*r*c - exponent e a b - j*normLevel a b c =
    c * (3*(r-j)) + (b * (3*(j*a-1)) + constantTerm j e a) := by
  unfold exponent normLevel constantTerm
  ring

theorem high_collapse (w : k → ℂ) {j : k} (hj : j ≠ 0) (e : k) :
    highSum w j e = w j * (7 * (7 * stdAddChar (constantTerm j e j⁻¹))) := by
  have h3 : (3:k) ≠ 0 := by decide
  simp only [highSum, high_phase, affine_sum, mul_eq_zero, h3, false_or, sub_eq_zero]
  rw [sum_eq_single j]
  · simp only [ite_true, ← mul_sum, affine_sum, mul_eq_zero, h3, false_or, sub_eq_zero]
    rw [sum_eq_single j⁻¹]
    · simp [hj]
    · intro a _ ha
      have h : j*a ≠ 1 := fun he => ha <| mul_left_cancel₀ hj (he.trans (mul_inv_cancel₀ hj).symm)
      simp [h]
    · simp
  · intro r _ hr
    simp [hr]
  · simp

theorem phase_ratio (j : k) :
    constantTerm j 1 j⁻¹ = j⁻¹ + constantTerm j (-1) j⁻¹ := by
  have h7 : (7:k) = 0 := by decide
  unfold constantTerm
  linear_combination -j⁻¹*h7

theorem high_ratio (w : k → ℂ) {j : k} (hj : j ≠ 0) :
    highSum w j 1 = stdAddChar j⁻¹ * highSum w j (-1) := by
  rw [high_collapse _ hj, high_collapse _ hj, phase_ratio, map_add_eq_mul]
  ring

theorem high_unequal (w : k → ℂ) {j : k} (hj : j ≠ 0) (hw : w j ≠ 0) :
    highSum w j 1 ≠ highSum w j (-1) := by
  rw [high_collapse _ hj, high_collapse _ hj, phase_ratio]
  intro h
  have h7 : (7:ℂ) ≠ 0 := by norm_num
  have e := mul_left_cancel₀ h7 (mul_left_cancel₀ h7 (mul_left_cancel₀ hw h))
  have h0 := injective_stdAddChar e
  exact (inv_ne_zero hj) (add_right_cancel <| h0.trans (zero_add _).symm)

end QV.Breaks
