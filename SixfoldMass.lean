import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Sixfold

open Filter
open scoped ComplexConjugate Topology

def cube (a b : ℂ) (r : ℝ) : ℝ := 1 + r + ‖b‖^2 + r * ‖a‖^2
def square (b : ℂ) (r : ℝ) : ℝ := 1 + r + ‖b‖^2

/-- b is the trace of the reciprocal of the first triple. -/
theorem cube_identity (a b : ℂ) (r : ℝ) :
    1 + (r : ℂ) + b * conj b + r * a * conj a = ↑(cube a b r) := by
  rw [mul_assoc _ a, Complex.mul_conj, Complex.mul_conj]
  simp [cube, Complex.sq_norm]

theorem square_identity (b : ℂ) (r : ℝ) :
    1 + (r : ℂ) + b * conj b = ↑(square b r) := by
  rw [Complex.mul_conj]
  simp [square, Complex.sq_norm]

theorem cube_lower (a b : ℂ) (r : ℝ) (h : 0 ≤ r) : 1 ≤ cube a b r :=
  le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right h) (sq_nonneg _))
    (mul_nonneg h (sq_nonneg _))

theorem square_lower (b : ℂ) (r : ℝ) (h : 0 ≤ r) : 1 ≤ square b r :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right h) (sq_nonneg _)

variable {ι : Type*}

theorem compare_sums (v m : ι → ℝ) (a b : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hm : ∀ i, 1 ≤ m i)
    (ha : HasSum v a) (hb : HasSum (fun i => v i * m i) b) : a ≤ b := by
  apply hasSum_le _ ha hb
  exact fun i => le_mul_of_one_le_right (hv i) (hm i)

/-- If the log derivative dominates the zeta log derivative term by term,
a holomorphic product at one is impossible. -/
theorem force_pole (v : ℝ → ι → ℝ) (m : ι → ℝ) (a b : ℝ → ℝ) (r : ℝ)
    (hv : ∀ s, 1 < s → ∀ i, 0 ≤ v s i)
    (hm : ∀ i, 1 ≤ m i)
    (ha : ∀ s, 1 < s → HasSum (v s) (a s))
    (hb : ∀ s, 1 < s → HasSum (fun i => v s i * m i) (b s))
    (ha' : Tendsto (fun s => (s-1) * a s) (𝓝[>] 1) (𝓝 1))
    (hb' : Tendsto (fun s => (s-1) * b s) (𝓝[>] 1) (𝓝 r)) :
    1 ≤ r := by
  apply le_of_tendsto_of_tendsto ha' hb'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_le_mul_of_nonneg_left
    (compare_sums _ _ _ _ (hv s hs) hm (ha s hs) (hb s hs)) (sub_nonneg.mpr (le_of_lt hs))

theorem mixed_control (a r : ℂ) : 2 * ‖a*r‖ ≤ ‖a‖^2 + ‖r‖^2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a‖ - ‖r‖)]

end QV.Sixfold
