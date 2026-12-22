import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Basic

/-! The coefficient of degree j in the product of (1-a)/(1-at).
The row sum through degree m-1 is precisely the dual thickening
multiplier. The uniform convergence permits the eigenvalues to vary. -/

open Filter Topology
noncomputable section
namespace QV.Projection

def convolution {K : Type*} [Semiring K] : List (ℕ → K) → ℕ → K
  | [], n => if n = 0 then 1 else 0
  | a :: l, n => ∑ p ∈ Finset.antidiagonal n, a p.1 * convolution l p.2

theorem convolution_abs {K : Type*} [NormedRing K] (l : List (ℕ → K))
    (hs : ∀ a ∈ l, Summable (fun n => ‖a n‖)) :
    Summable (fun n => ‖convolution l n‖) := by
  induction l with
  | nil =>
    apply (hasSum_single 0 _).summable
    intro b hb
    simp [convolution, hb]
  | cons a l ih =>
    simp only [convolution]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm
      (hs a List.mem_cons_self) (ih fun b hb => hs b (List.mem_cons_of_mem _ hb))

theorem convolution_mass (l : List (ℕ → ℂ))
    (hs : ∀ a ∈ l, Summable (fun n => ‖a n‖))
    (hm : ∀ a ∈ l, ∑' n, a n = 1) :
    ∑' n, convolution l n = 1 := by
  induction l with
  | nil =>
    simp [convolution]
  | cons a l ih =>
    have ht := fun b (hb : b ∈ l) => hs b (List.mem_cons_of_mem a hb)
    simp only [convolution]
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (hs a List.mem_cons_self) (convolution_abs l ht),
        hm a List.mem_cons_self, one_mul]
    exact ih ht fun b hb => hm b (List.mem_cons_of_mem a hb)

def normalized (a : ℂ) (n : ℕ) : ℂ := (1 - a) * a ^ n
def dominating (r : ℝ) (n : ℕ) : ℝ := (1 + r) * r ^ n

theorem normalized_bound {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (n : ℕ) :
    ‖normalized a n‖ ≤ dominating r n := by
  rw [normalized, norm_mul, norm_pow, dominating]
  have hb : ‖1 - a‖ ≤ 1 + r := by
    simpa only [norm_one] using (norm_sub_le (1 : ℂ) a).trans
      (add_le_add_right ha ‖(1 : ℂ)‖)
  exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) ha n)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hb)

theorem normalized_mass {a : ℂ} (ha : ‖a‖ < 1) :
    ∑' n, normalized a n = 1 := by
  unfold normalized
  rw [(summable_geometric_of_norm_lt_one ha).tsum_mul_left]
  exact mul_neg_geom_series a ha

theorem dominating_sum {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (d : ℕ) :
    Summable (convolution (List.replicate d (dominating r))) := by
  apply Summable.of_norm
  apply convolution_abs
  intro a ha
  have he := (List.mem_replicate.mp ha).2
  subst a
  simp only [dominating, norm_mul, norm_pow]
  exact (hasSum_geometric_of_lt_one (norm_nonneg _) (by rwa [Real.norm_of_nonneg hr])).summable.mul_left _

def normalTerm (l : List ℂ) := convolution (l.map normalized)
def majorant (r : ℝ) (d : ℕ) := convolution (List.replicate d (dominating r))

theorem normal_bound {r : ℝ} (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ r) (n : ℕ) :
    ‖normalTerm l n‖ ≤ majorant r l.length n := by
  induction l generalizing n with
  | nil =>
    by_cases h : n = 0 <;> simp [normalTerm, majorant, convolution, h]
  | cons a l ih =>
    have hb := normalized_bound (hl a List.mem_cons_self)
    have hc := ih (fun b h => hl b (List.mem_cons_of_mem a h))
    simp only [normalTerm, majorant, List.map_cons, List.length_cons,
      List.replicate_succ, convolution]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro p _
    rw [norm_mul]
    exact mul_le_mul (hb _) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (hb _))

theorem normal_mass (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ < 1) :
    ∑' n, normalTerm l n = 1 := by
  apply convolution_mass
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    simp only [normalized, norm_mul, norm_pow]
    exact (hasSum_geometric_of_lt_one (norm_nonneg _) (hl a ha)).summable.mul_left _
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact normalized_mass (hl a ha)

theorem dual_thickening_uniform (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    TendstoUniformlyOn (fun m (l : List ℂ) => ∑ n ∈ Finset.range m, normalTerm l n)
      (fun _ => 1) atTop {l | l.length = d ∧ ∀ a ∈ l, ‖a‖ ≤ r} := by
  have ht := tendstoUniformlyOn_tsum_nat (f := fun n l => normalTerm l n)
    (s := {l | l.length = d ∧ ∀ a ∈ l, ‖a‖ ≤ r})
    (dominating_sum hr h d) (by
      intro n l hl
      have he : l.length = d := hl.1
      rw [← he]
      exact normal_bound l hl.2 n)
  apply ht.congr_right
  intro l hl
  exact normal_mass l fun a ha => lt_of_le_of_lt (hl.2 a ha) h

end QV.Projection
