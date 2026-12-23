import SixfoldMass
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
namespace QV.Sixfold

open Filter
open scoped Topology

variable {ι : Type*}

theorem summable_mixed (a r : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : Summable fun i => w i * ‖a i‖^2)
    (hr : Summable fun i => w i * ‖r i‖^2) :
    Summable fun i => w i * ‖a i * r i‖ := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) _ (ha.add hr)
  intro i
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  linarith [mixed_control (a i) (r i),norm_nonneg (a i * r i)]

theorem summable_phase (a r v : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, ‖v i‖ ≤ w i)
    (ha : Summable fun i => w i * ‖a i‖^2)
    (hr : Summable fun i => w i * ‖r i‖^2) :
    Summable fun i => v i * (a i * r i) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ (summable_mixed a r w hw ha hr)
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

theorem cube_exclusion (v : ℝ → ι → ℝ) (x y : ι → ℂ) (t : ι → ℝ)
    (a b : ℝ → ℝ) (r : ℝ) (hr : r ≤ 0)
    (hv : ∀ s, 1 < s → ∀ i, 0 ≤ v s i) (ht : ∀ i, 0 ≤ t i)
    (ha : ∀ s, 1 < s → HasSum (v s) (a s))
    (hb : ∀ s, 1 < s → HasSum (fun i => v s i * cube (x i) (y i) (t i)) (b s))
    (ha' : Tendsto (fun s => (s-1) * a s) (𝓝[>] 1) (𝓝 1))
    (hb' : Tendsto (fun s => (s-1) * b s) (𝓝[>] 1) (𝓝 r)) : False := by
  have := force_pole v _ a b r hv (fun i => cube_lower (x i) (y i) _ (ht i)) ha hb ha' hb'
  linarith

theorem square_exclusion (v : ℝ → ι → ℝ) (y : ι → ℂ) (t : ι → ℝ)
    (a b : ℝ → ℝ) (hv : ∀ s, 1 < s → ∀ i, 0 ≤ v s i) (ht : ∀ i, 0 ≤ t i)
    (ha : ∀ s, 1 < s → HasSum (v s) (a s))
    (hb : ∀ s, 1 < s → HasSum (fun i => v s i * square (y i) (t i)) (b s))
    (ha' : Tendsto (fun s => (s-1) * a s) (𝓝[>] 1) (𝓝 1))
    (hb' : Tendsto (fun s => (s-1) * b s) (𝓝[>] 1) (𝓝 0)) : False := by
  have := force_pole v _ a b 0 hv (fun i => square_lower (y i) _ (ht i)) ha hb ha' hb'
  linarith

end QV.Sixfold
