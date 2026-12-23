import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace QV.Every

open Filter
open scoped Topology ComplexConjugate

theorem character_weight (x : ℂ) (hx : ‖x‖ = 1) :
    2 - x - conj x = (1-x)*conj (1-x) := by
  have h : x * conj x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
    norm_num
  rw [map_sub, map_one]
  linear_combination -h

theorem coefficient (x a R Y : ℂ) (hx : ‖x‖=1) :
    2*(2-x-conj x)*(R-a*conj Y)*(conj R-conj a*Y) =
      ↑(2*‖1-x‖^2*‖R-a*conj Y‖^2 : ℝ) := by
  have t : conj R-conj a*Y = conj (R-a*conj Y) := by simp
  rw [t, character_weight x hx, Complex.mul_conj, mul_assoc _ (R-a*conj Y),
    Complex.mul_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.sq_norm]

def mass (x z : ℂ) : ℝ := 2*‖1-x‖^2*‖z‖^2

theorem mass_nonneg (x z : ℂ) : 0 ≤ mass x z :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

theorem scaled_residue (f : ℝ → ℝ) (r : ℝ)
    (hf : ∀ s, 1 < s → 0 ≤ f s)
    (ht : Tendsto (fun s => (s-1) * f s) (𝓝[>] 1) (𝓝 r)) :
    0 ≤ r := by
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (hf s hs)

/-- Each index can be a power of a place, with a positive logarithmic weight.
The analytic hypotheses give summation on the right of one and the residue. -/
theorem square_residue {ι : Type*} (x z : ι → ℂ) (w : ℝ → ι → ℝ)
    (hw : ∀ s, 1 < s → ∀ i, 0 ≤ w s i) (f : ℝ → ℝ) (r : ℝ)
    (hsum : ∀ s, 1 < s → HasSum (fun i => w s i * mass (x i) (z i)) (f s))
    (ht : Tendsto (fun s => (s-1) * f s) (𝓝[>] 1) (𝓝 r)) :
    0 ≤ r := by
  apply scaled_residue f r _ ht
  intro s hs
  apply ge_of_tendsto (hsum s hs)
  filter_upwards with u
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw s hs i) (mass_nonneg _ _))

end QV.Every
