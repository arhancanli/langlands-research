import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace QV.Sieve

/-! A positive semidefinite Gram form suffices. No completeness or
nondegeneracy is assumed. Work with centered real tests, and apply
to the real and imaginary parts of a trace separately. -/
open Finset
variable {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem center_cross (u v w : E)
    (hu : B u u = 1) (hv : B v u = 1) (hw : B u w = 1)
    (hc : B v w = 1) : B (v-u) (w-u) = 0 := by
  simp [map_sub, LinearMap.sub_apply, hu, hv, hw, hc]

theorem center_norm (u v : E)
    (hu : B u u = 1) (hv : B v u = 1) (hv' : B u v = 1) :
    B (v-u) (v-u) = B v v - 1 := by
  simp [map_sub, LinearMap.sub_apply, hu, hv, hv']

theorem all_equal (x u : E) (v : I → E) (h : ∀ i, B x (v i) = 0) :
    ∀ i, B x (v i - u) = -B x u := by
  intro i
  rw [map_sub, h, zero_sub]

def testSum (s : Finset I) (v : I → E) (a : I → ℝ) : E :=
  ∑ i ∈ s, a i • v i

theorem test_single (s : Finset I) (v : I → E) (a : I → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → B (v i) (v j) = 0)
    {i : I} (hi : i ∈ s) :
    B (v i) (testSum s v a) = a i * B (v i) (v i) := by
  unfold testSum
  rw [map_sum, sum_eq_single_of_mem i hi]
  · simp
  · intro j hj hji
    simp [h i hi j hj hji]

theorem norm_sum_bound (s : Finset I) (v : I → E) (a : I → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → B (v i) (v j) = 0)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i * B (v i) (v i) ≤ 1) :
    B (testSum s v a) (testSum s v a) ≤ ∑ i ∈ s, a i := by
  let y := testSum s v a
  change B (∑ i ∈ s, a i • v i) y ≤ _
  rw [map_sum, LinearMap.sum_apply]
  refine sum_le_sum fun i hi => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change a i * B (v i) (testSum s v a) ≤ _
  rw [test_single B s v a h hi]
  exact mul_le_of_le_one_right (ha i hi) (hb i hi)

theorem weighted_bessel (s : Finset I) (v : I → E) (a : I → ℝ)
    (pos : ∀ x, 0 ≤ B x x) (symm : ∀ x y, B x y = B y x)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → B (v i) (v j) = 0)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i * B (v i) (v i) ≤ 1)
    (x : E) (m : ℝ) (hx : ∀ i ∈ s, B x (v i) = m) :
    (∑ i ∈ s, a i) * m^2 ≤ B x x := by
  let y := testSum s v a
  have hy : B x y = (∑ i ∈ s, a i) * m := by
    unfold y testSum
    rw [map_sum, sum_mul]
    exact sum_congr rfl fun i hi => by simp [hx i hi]
  have hy' : B y x = (∑ i ∈ s, a i) * m := (symm y x).trans hy
  have ht := pos (x - m • y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hy, hy'] at ht
  have hq : B y y ≤ ∑ i ∈ s, a i := norm_sum_bound B s v a h ha hb
  nlinarith only [ht, mul_le_mul_of_nonneg_left hq (sq_nonneg m)]

theorem zero_of_unbounded_mass {m C : ℝ}
    (h : ∀ t : ℝ, ∃ a, t < a ∧ a * m^2 ≤ C) : m = 0 := by
  by_contra he
  have hm : 0 < m^2 := sq_pos_of_ne_zero he
  obtain ⟨a,ht,ha⟩ := h (C / m^2)
  exact (not_lt_of_ge ha) ((div_lt_iff₀ hm).mp ht)

theorem zero_pairing (v : I → E) (a : I → ℝ)
    (pos : ∀ x, 0 ≤ B x x) (symm : ∀ x y, B x y = B y x)
    (h : ∀ i j, j ≠ i → B (v i) (v j) = 0)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i * B (v i) (v i) ≤ 1)
    (unbounded : ∀ t : ℝ, ∃ s : Finset I, t < ∑ i ∈ s, a i)
    (x : E) (m : ℝ) (hx : ∀ i, B x (v i) = m) : m = 0 := by
  apply zero_of_unbounded_mass (C := B x x)
  intro t
  obtain ⟨s,hs⟩ := unbounded t
  exact ⟨_,hs,weighted_bessel B s v a pos symm (fun i _ j _ => h i j)
    (fun i _ => ha i) (fun i _ => hb i) x m (fun i _ => hx i)⟩

end QV.Sieve
