import ClusterTail
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
open Finset Filter
open scoped Topology

namespace QV.Orbit

theorem tendsto_edges (n : ℕ) : Tendsto (edges n) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s ∪ s.image fun j => j - (n : ℤ))] with t ht
  intro j hj
  exact mem_filter.mpr ⟨ht (mem_union_left _ hj), ht
    (mem_union_right _ (mem_image_of_mem (fun j => j - (n : ℤ)) hj))⟩

theorem summable_envelope {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {b : ℤ → ℂ} {c : ℤ}
    (hb : ∀ j, ‖b j‖ ≤ A * r ^ (j-c).natAbs) : Summable b := by
  have hg : Summable (fun i : ℤ => r ^ i.natAbs) := by
    have h1 := hasSum_geometric_of_lt_one hr hr'
    refine (HasSum.of_nat_of_neg (g := (1-r)⁻¹) (g' := (1-r)⁻¹) ?_ ?_).summable
    · simpa using h1
    · simpa using h1
  have hi : Function.Injective (fun j : ℤ => j - c) := fun _ _ h => sub_left_injective h
  exact Summable.of_norm_bounded ((hg.comp_injective hi).mul_left A) hb

theorem summable_adjacent {b : ℤ → ℂ} (hu : ∀ j, ‖1 + b j‖ = 1)
    (hs : Summable b) (n : ℕ) : Summable (fun j => b j * b (j - n)) := by
  refine Summable.of_norm_bounded (hs.norm.mul_right 2) fun j => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_sub_le (1 + b (j - n)) 1
  rw [hu, norm_one, add_sub_cancel_left, one_add_one_eq_two] at h
  exact h

/-- In the sum over residues of products on each infinite progression, the
singleton and adjacent correlation terms approximate the deviation from n. -/
theorem correlation_bound {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {b : ℤ → ℂ} {c : ℤ}
    (hu : ∀ j, ‖1 + b j‖ = 1) (hb : ∀ j, ‖b j‖ ≤ A * r ^ (j-c).natAbs)
    {n : ℕ} (hn : 0 < n) {P : ℕ → ℂ}
    (hp : ∀ a < n, HasProd (fun j : ℤ => if j % n = (a : ℤ) then 1 + b j else 1) (P a)) :
    ‖(∑ a ∈ range n, P a) - n - ∑' j, b j - ∑' j, b j * b (j - n)‖ ≤ A^2 * tail r (2*n) := by
  have hs := summable_envelope hr hr' hb
  have ht := summable_adjacent hu hs n
  have ho : Tendsto (fun s => orbit n s b) atTop (𝓝 (∑ a ∈ range n, P a)) := by
    refine tendsto_finsetSum (range n) (a := P) (f := fun (i : ℕ) s => phase n s b i) fun i hi => ?_
    simp only [phase, prod_filter]
    exact hp i (mem_range.mp hi)
  have hadj : Tendsto (fun s => ∑ j ∈ edges n s, b j * b (j - n)) atTop
      (𝓝 (∑' j, b j * b (j - n))) := ht.hasSum.comp (tendsto_edges n)
  have hsum : Tendsto (fun s : Finset ℤ => ∑ j ∈ s, b j) atTop (𝓝 (∑' j, b j)) := hs.hasSum
  refine le_of_tendsto (((ho.sub_const (n : ℂ)).sub hsum).sub hadj).norm ?_
  exact Eventually.of_forall (cluster_bound hr hr' hu hb hn)

end QV.Orbit
