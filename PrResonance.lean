import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The determinant test at a compact centralizer element. Use r for the
positive square root of q, b for a normalized curve eigenvalue and z for
the compact factor in an adjoint eigenvalue. -/
noncomputable section
namespace QV.Principal
open Finset

theorem resonance_weight (r b z : ℂ) (j : ℤ)
    (hr : 1 < ‖r‖) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1)
    (zero : 1 - b * z * r ^ (j + 1) = 0) :
    j = -1 ∧ b * z = 1 := by
  have e := (sub_eq_zero.mp zero).symm
  have en := congrArg norm e
  rw [norm_mul, norm_mul, hb, hz, norm_zpow, norm_one, one_mul, one_mul] at en
  have he : j + 1 = 0 :=
    (zpow_right_strictMono₀ hr).injective (en.trans (zpow_zero _).symm)
  refine ⟨by omega, ?_⟩
  rwa [he, zpow_zero, mul_one] at e

theorem even_avoids_resonance (r b z : ℂ) (j : ℤ)
    (hr : 1 < ‖r‖) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) :
    1 - b * z * r ^ (2 * j + 1) ≠ 0 := by
  intro h
  have he := (resonance_weight r b z (2*j) hr hb hz h).1
  omega

theorem finite_order_criterion (r b z : ℂ) (j : ℤ)
    (hr : 1 < ‖r‖) (hb : ‖b‖ = 1)
    (n : ℕ) (hn : n ≠ 0) (hz : z ^ n = 1)
    (zero : 1 - b * z * r ^ (j + 1) = 0) :
    j = -1 ∧ b ^ n = 1 := by
  obtain ⟨hj, he⟩ := resonance_weight r b z j hr hb
    (Complex.norm_eq_one_of_pow_eq_one hz hn) zero
  refine ⟨hj, ?_⟩
  have h := congrArg (fun a : ℂ => a ^ n) he
  simpa only [mul_pow, hz, mul_one, one_pow] using h

theorem determinant_nonzero {I J : Type*} (s : Finset I) (t : Finset J)
    (r : ℂ) (b : I → ℂ) (z : J → ℂ) (w : J → ℤ)
    (hr : 1 < ‖r‖) (hb : ∀ i ∈ s, ‖b i‖ = 1)
    (hfree : ∀ i ∈ s, ∀ n : ℕ, n ≠ 0 → b i ^ n ≠ 1)
    (hz : ∀ j ∈ t, ∃ n : ℕ, n ≠ 0 ∧ z j ^ n = 1) :
    (∏ i ∈ s, ∏ j ∈ t, (1 - b i * z j * r ^ (w j + 1))) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mpr fun j hj h => ?_
  obtain ⟨n, hn, e⟩ := hz j hj
  exact hfree i hi n hn (finite_order_criterion r (b i) (z j) (w j) hr (hb i hi) n hn e h).2

end QV.Principal
