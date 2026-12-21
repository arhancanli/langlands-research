import Sampling
import GridTensor

/-! Exact one-variable estimates with noisy samples. -/
noncomputable section
open Matrix Set QV.Angular
namespace QV.Grid

def width (n : ℕ) : ℝ := n + 1
def remConst (n : ℕ) : ℝ := (width n)^(n+1) / n.factorial

def rowNorm (n : ℕ) (i : Fin (n+1)) := ∑ j, ‖(vand (n+1) 0)⁻¹ i j‖

def amplification (n : ℕ) : ℝ :=
  (2 + ∑ i, rowNorm n i) * (1 + remConst n)

def LineSmooth (n : ℕ) (f : ℝ → ℂ) (R : ℝ) : Prop :=
  ContDiffOn ℝ (n+1) f (Icc 0 (width n)) ∧ ∀ x ∈ Icc 0 (width n),
    ‖iteratedDerivWithin (n+1) f (Icc 0 (width n)) x‖ ≤ R

theorem rem_nonneg (n : ℕ) : 0 ≤ remConst n := by unfold remConst width; positivity
theorem row_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ rowNorm n i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem amp_one (n : ℕ) : 1 ≤ amplification n := by
  have hr := rem_nonneg n
  have hs : 0 ≤ ∑ i, rowNorm n i := Finset.sum_nonneg fun i _ => row_nonneg n i
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem line_remainder {n : ℕ} {f : ℝ → ℂ} {R x : ℝ} (hf : LineSmooth n f R)
    (hx : x ∈ Icc 0 (width n)) :
    ‖f x - evalAt x (tcoeff n (width n) f)‖ ≤ remConst n * R := by
  rw [← taylor_eval]
  refine (taylor_mean_remainder_bound (show 0 ≤ width n by unfold width; positivity)
     hf.1 hx hf.2).trans ?_
  rw [sub_zero, remConst, div_mul_eq_mul_div, mul_comm _ R]
  have hR := (norm_nonneg _).trans (hf.2 x hx)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) hR) (by positivity)

theorem line_coeff {n : ℕ} {f : ℝ → ℂ} {B R : ℝ}
    (hf : LineSmooth n f R) (hb : ∀ j : Fin (n+1), ‖f j‖ ≤ B) (i : Fin (n+1)) :
    ‖tcoeff n (width n) f i‖ ≤ rowNorm n i * (B + remConst n * R) := by
  let p := tcoeff n (width n) f
  let V := vand (n+1) 0
  have hv : ∀ j : Fin (n+1), ‖(V *ᵥ p) j‖ ≤ B + remConst n * R := by
    intro j
    have hj : (j : ℝ) ∈ Icc 0 (width n) := by
      refine ⟨by positivity, ?_⟩
      unfold width
      exact_mod_cast j.isLt.le
    have he : (V *ᵥ p) j = evalAt (j:ℝ) p := by
      simp [V, vand, node, Matrix.mulVec, dotProduct, vandermonde_apply, evalAt]
    rw [he, add_comm B]
    refine (norm_le_norm_sub_add _ (f j)).trans (add_le_add ?_ (hb j))
    rw [norm_sub_rev]
    exact line_remainder hf hj
  have he : V⁻¹ *ᵥ V *ᵥ p = p := by
    rw [mulVec_mulVec, nonsing_inv_mul V (vand_unit _ _), one_mulVec]
  change ‖p i‖ ≤ _
  conv_lhs => rw [← he]
  rw [rowNorm, Finset.sum_mul]
  refine (norm_sum_le Finset.univ (fun j => V⁻¹ i j * (V *ᵥ p) j)).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)

theorem noise {n : ℕ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    B + remConst n * R ≤ (1 + remConst n) * (B + R) := by
  have := rem_nonneg n
  nlinarith

theorem line_value {n : ℕ} {f : ℝ → ℂ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hf : LineSmooth n f R) (hb : ∀ j : Fin (n+1), ‖f j‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f x‖ + R ≤ amplification n * (B + R) := by
  have hr := rem_nonneg n
  have he := line_remainder hf (show x ∈ Icc 0 (width n) from
    ⟨hx.1, hx.2.trans (by unfold width; simp)⟩)
  have hp : ‖evalAt x (tcoeff n (width n) f)‖ ≤
      (∑ i, rowNorm n i) * (B + remConst n * R) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans (line_coeff hf hb i)
  have hs : 0 ≤ ∑ i, rowNorm n i := Finset.sum_nonneg fun i _ => row_nonneg n i
  have hh := mul_le_mul_of_nonneg_left (noise (n := n) hB hR) hs
  have h := (norm_le_norm_sub_add (f x) _).trans (add_le_add he hp)
  unfold amplification
  nlinarith [mul_nonneg hr hB, mul_nonneg hr hR]

theorem line_first {n : ℕ} (hn : 0 < n) {f : ℝ → ℂ} {B R : ℝ} (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hf : LineSmooth n f R) (hb : ∀ j : Fin (n+1), ‖f j‖ ≤ B) :
    ‖derivWithin f (Icc 0 (width n)) 0‖ + R ≤ amplification n * (B + R) := by
  let i : Fin (n+1) := ⟨1, by omega⟩
  have hf1 : tcoeff n (width n) f i = derivWithin f (Icc 0 (width n)) 0 := by simp [tcoeff, i]
  have hrow : rowNorm n i ≤ ∑ j, rowNorm n j :=
    Finset.single_le_sum (f := rowNorm n) (fun j _ => row_nonneg n j) (Finset.mem_univ i)
  have hr := rem_nonneg n
  rw [← hf1]
  have he := (line_coeff hf hb i).trans (mul_le_mul hrow (noise hB hR) (by positivity)
    ((row_nonneg n i).trans hrow))
  unfold amplification
  nlinarith [mul_nonneg hr hB, mul_nonneg hr hR]

end QV.Grid
