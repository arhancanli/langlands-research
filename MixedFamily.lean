import MixedTraces
import Mathlib.Tactic.Positivity

noncomputable section
namespace QV.Mixed

open Finset Filter
open scoped Topology ComplexConjugate

variable {ι : Type*}

/-- The center is the total scalar mass of the tests. -/
def cross (s : Finset ι) (w : ι → ℝ) (r a : ι → ℂ) (h : ι → ℝ) :=
  ∑ i ∈ s, (w i : ℂ) * r i * (star (a i) * h i)

def fourth (s : Finset ι) (w z : ι → ℝ) := ∑ i ∈ s, w i * (z i)^4

theorem centered (s : Finset ι) (w : ι → ℝ) (r a : ι → ℂ) (h : ι → ℝ) (b : ℝ) :
    cross s w r a h - (b:ℂ) * pairing s w r a =
    cross s w r a (fun i => h i - b) := by
  unfold cross pairing
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sub]
  simp only [Complex.star_def]
  ring

theorem centered_bound (s : Finset ι) (w : ι → ℝ) (r a : ι → ℂ) (h : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (c u v : ℝ)
    (hr : mass s w r ≤ u) (ha : fourth s w (fun i => ‖a i‖) ≤ v)
    (hz : fourth s w (fun i => h i - b) ≤ c*b^3) :
    ‖cross s w r a h - b*pairing s w r a‖^4 ≤ u^2*v*c*b^3 := by
  rw [centered, mul_assoc _ c]
  refine le_trans (bound_on_trace s w _ r a hw) ?_
  have hp (x : ι → ℝ) : 0 ≤ fourth s w x :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  have hu : 0 ≤ mass s w r :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu hr 2) ha (hp _) (sq_nonneg _))
    hz (hp _) (mul_nonneg (sq_nonneg _) ((hp _).trans ha))

/-- Discard auxiliary factors from a mixed moment with only the second
moment of the first trace and the fourth moment of the second. -/
theorem discard {α : Type*} {l : Filter α} (s : α → Finset ι) (w : α → ι → ℝ)
    (r a : ι → ℂ) (u v c : ℝ)
    (hw : ∀ x, ∀ i ∈ s x, 0 ≤ w x i)
    (hr : ∀ᶠ x in l, mass (s x) (w x) r ≤ u)
    (ha : ∀ᶠ x in l, fourth (s x) (w x) (fun i => ‖a i‖) ≤ v)
    (tests : ∀ t : ℝ, ∃ b : ℝ, t < b ∧ ∃ h : ι → ℝ,
      Tendsto (fun x => cross (s x) (w x) r a h) l (𝓝 0) ∧
      ∀ᶠ x in l, fourth (s x) (w x) (fun i => h i - b) ≤ c*b^3) :
    Tendsto (fun x => pairing (s x) (w x) r a) l (𝓝 0) := by
  refine weighted_limit _ (u^2*v*c) ?_
  intro t
  obtain ⟨b,hb,h,hg,hz⟩ := tests t
  refine ⟨b,hb,_,hg,?_⟩
  filter_upwards [hr,ha,hz] with x hx hy hk
  exact centered_bound _ _ r a h b (hw x) c u v hx hy hk

end QV.Mixed
