import NormSelect

/-! Finite large sieve after composing the twists with a map of bounded fibers. -/
noncomputable section
open Finset
namespace QV.NormFiber
open QV.NormSieve
variable {ι κ α : Type*} [DecidableEq κ]
variable (s : Finset ι) (p : ι → κ) (f : ι → ℂ)
def push (j : κ) : ℂ := ∑ i ∈ s with p i = j, f i

theorem regroup {v : Finset κ} (hp : ∀ i ∈ s, p i ∈ v) (a : κ → ℂ) :
    (∑ j ∈ v, push s p f j * a j) = ∑ i ∈ s, f i * a (p i) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hp (fun i => f i * a (p i)))
  apply sum_congr rfl
  intro j _
  rw [push, sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [(mem_filter.mp hi).2]

theorem individual {j : κ} {C D : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C)
    (hm : ((s.filter (fun i => p i = j)).card : ℝ) ≤ D) :
    ‖push s p f j‖ ≤ D*C := by
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ C (fun i hi => hf _ (mem_filter.mp hi).1))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hm hc

theorem fiber_sq (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ s.card * energy s f := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa [energy] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)

theorem energy_push {v : Finset κ} (hp : ∀ i ∈ s, p i ∈ v)
    {D : ℝ} (hm : ∀ j ∈ v, ((s.filter (fun i => p i = j)).card : ℝ) ≤ D) :
    energy v (push s p f) ≤ D * energy s f := by
  unfold energy
  conv_rhs => rw [← sum_fiberwise_of_maps_to hp (fun i => ‖f i‖^2), mul_sum]
  apply sum_le_sum
  intro j hj
  exact (fiber_sq _ f).trans (mul_le_mul_of_nonneg_right (hm _ hj) (energy_nonneg _ _))

theorem transport {t : Finset α} {v : Finset κ} {A : α → κ → ℂ} {D Y E : ℝ}
    (hp : ∀ i ∈ s, p i ∈ v)
    (hm : ∀ j ∈ v, ((s.filter (fun i => p i = j)).card : ℝ) ≤ D)
    (hy : 0 ≤ Y) (he : 0 ≤ E)
    (hi : ∀ j ∈ t, ‖gram v A j j‖ ≤ Y)
    (ho : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → ‖gram v A j k‖ ≤ E) :
    energy t (eval s (fun j i => A j (p i)) f) ≤
      (Y+t.card*E)*(D*energy s f) := by
  have h : eval s (fun j i => A j (p i)) f = eval v A (push s p f) := by
    funext j
    exact (regroup s p f hp (A j)).symm
  rw [h]
  exact (row_bound hy he hi ho _).trans
    (mul_le_mul_of_nonneg_left (energy_push s p f hp hm) (by positivity))

end QV.NormFiber
