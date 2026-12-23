import MixedFamily

noncomputable section
namespace QV.Mixed

open Finset Filter
open scoped Topology

variable {α ι : Type*} {l : Filter α} [l.NeBot]

/-- The analytic exclusion. All information from cusps, fields and
potential automorphy is explicit in the hypotheses. -/
theorem no_sum (s : α → Finset ι) (w : α → ι → ℝ)
    (r a : ι → ℂ) (v c : ℝ)
    (hw : ∀ x, ∀ i ∈ s x, 0 ≤ w x i)
    (full : Tendsto (fun x => mass (s x) (w x) (a+r)) l (𝓝 1))
    (plane : Tendsto (fun x => mass (s x) (w x) a) l (𝓝 1))
    (ha : ∀ᶠ x in l, fourth (s x) (w x) (fun i => ‖a i‖) ≤ v)
    (tests : ∀ t : ℝ, ∃ b : ℝ, t < b ∧ ∃ h : ι → ℝ,
      Tendsto (fun x => cross (s x) (w x) r a h) l (𝓝 0) ∧
      ∀ᶠ x in l, fourth (s x) (w x) (fun i => h i - b) ≤ c*b^3)
    (g : α → ℝ) (d : ℝ) (hg : Tendsto g l (𝓝 1))
    (wit : ∀ᶠ x in l, g x ≤ d*mass (s x) (w x) r) : False := by
  have hb : ∀ᶠ x in l, mass (s x) (w x) r ≤ 8 := by
    filter_upwards [full.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),
      plane.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x hf hp
    change mass _ _ _ ≤ 2 at hf hp
    refine le_trans (b := 2*(mass (s x) (w x) (a+r)+mass (s x) (w x) a)) ?_
      (by linarith)
    unfold mass
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := trace_bound (a i+r i) (a i)
    rw [add_sub_cancel_left] at h
    rw [Pi.add_apply,← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (hw x i hi)
  have hm := discard s w r a 8 v c hw hb ha tests
  exact witness_exclusion _ g d wit (trace_limit s w r a full plane hm) hg

end QV.Mixed
