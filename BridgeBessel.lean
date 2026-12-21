import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite overlap and the obstruction to a fixed relation between two
unitary coordinates in a chamber with a Bessel bound. -/
noncomputable section
namespace QV.Bridge
open Finset

theorem fiber_bound {I : Type*} (s : Finset I) (f : I → ℂ)
    {b : ℝ} (h : (s.card : ℝ) ≤ b) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ b * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem finite_bessel {I J : Type*} (t : Finset J) (s : J → Finset I)
    (f : I → ℂ) (μ : J → ℝ) {b S : ℝ}
    (hp : ∀ j ∈ t, 0 ≤ μ j) (hc : ∀ j ∈ t, ((s j).card : ℝ) ≤ b)
    (hu : ∑ j ∈ t, μ j * (∑ i ∈ s j, ‖f i‖ ^ 2) = S) :
    ∑ j ∈ t, μ j * ‖∑ i ∈ s j, f i‖ ^ 2 ≤ b * S := by
  rw [← hu, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (fiber_bound _ f (hc j hj)) (hp j hj)

theorem focus_term {z u c : ℂ} {a b : ℕ} (h : z ^ a = c * u ^ b)
    (hc : c ≠ 0) {i m : ℕ} (hi : i ≤ m) :
    (c⁻¹) ^ i * (z ^ (a*i) * u ^ (b*(m-i))) = (u ^ b) ^ m := by
  rw [pow_mul, pow_mul, h, mul_pow, ← mul_assoc, ← mul_assoc,
    ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul, ← pow_add, Nat.add_sub_of_le hi]

theorem focus_sum {z u c : ℂ} {a b : ℕ} (h : z ^ a = c * u ^ b)
    (hc : c ≠ 0) (m : ℕ) :
    (∑ i ∈ range m, (c⁻¹) ^ i * (z ^ (a*i) * u ^ (b*(m-i)))) =
       (m : ℂ) * (u ^ b) ^ m := by
  calc
    _ = ∑ _i ∈ range m, (u ^ b) ^ m := by
      exact sum_congr rfl fun _ hi => focus_term h hc (mem_range.mp hi).le
    _ = _ := by simp

theorem focus_norm {z u c : ℂ} {a b : ℕ} (h : z ^ a = c * u ^ b)
    (hc : c ≠ 0) (hu : ‖u‖ = 1) (m : ℕ) :
    ‖∑ i ∈ range m, (c⁻¹) ^ i * (z ^ (a*i) * u ^ (b*(m-i)))‖ ^ 2 =
       (m : ℝ) ^ 2 := by
  rw [focus_sum h hc, norm_mul, norm_pow, norm_pow, hu]
  simp

theorem no_quadratic_mass {d B : ℝ} (hd : 0 ≤ d)
    (h : ∀ m : ℕ, (m : ℝ) ^ 2 * d ≤ B * m) : d = 0 := by
  by_contra hne
  have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (B/d) 0)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right ..) hn
  have hm := (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_left ..) hn)
  have hn' := mul_lt_mul_of_pos_right hm hp
  nlinarith [h n]

/-- Fixed modulus-one relations have zero weighted mass. The hypothesis
is the bound on the coefficient vectors restricted to this level set. -/
theorem relation_mass {z u c : ℂ} {a b : ℕ} (h : z ^ a = c * u ^ b)
    (hc : ‖c‖ = 1) (hu : ‖u‖ = 1) {d B : ℝ} (hd : 0 ≤ d)
    (bound : ∀ m : ℕ, ‖∑ i ∈ range m, (c⁻¹) ^ i * (z ^ (a*i) * u ^ (b*(m-i)))‖ ^ 2 * d
      ≤ B * ∑ i ∈ range m, ‖(c⁻¹) ^ i‖ ^ 2) : d = 0 := by
  have hn : c ≠ 0 := by intro h0; simp [h0] at hc
  apply no_quadratic_mass (B := B) hd
  intro m
  have ht := bound m
  rw [focus_norm h hn hu] at ht
  simpa [norm_inv, hc] using ht

end QV.Bridge
end
