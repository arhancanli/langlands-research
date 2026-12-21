import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Comparison of complex Gamma norms at two positive abscissae.
The common vertical decay is retained by taking the quotient before the limit. -/
noncomputable section
open Complex Filter
namespace QV.Vertical

def coord (x t : ℝ) : ℂ := (x : ℂ) + t * I

@[simp] lemma coord_re (x t : ℝ) : (coord x t).re = x := by simp [coord]
@[simp] lemma coord_im (x t : ℝ) : (coord x t).im = t := by simp [coord]

lemma sq_coord (x t : ℝ) : ‖coord x t‖ ^ 2 = x^2 + t^2 := by
  rw [Complex.sq_norm, normSq_apply, coord_re, coord_im]
  ring

lemma coord_ne {x : ℝ} (hx : 0 < x) (t : ℝ) : coord x t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [coord_re, zero_re] at h'
  exact hx.ne' h'

lemma fraction_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (t : ℝ) :
    x / ‖coord x t‖ ≤ y / ‖coord y t‖ := by
  have hy := hx.trans_le hxy
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (coord_ne hx t)) (norm_pos_iff.mpr (coord_ne hy t))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_coord, sq_coord]
  have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

lemma seq_ratio {x : ℝ} (hx : 0 < x) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq (coord x t) n‖ / ‖GammaSeq (x : ℂ) n‖ =
      ∏ j ∈ Finset.range (n+1), (x + (j : ℝ)) / ‖coord (x+j) t‖ := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hc (s : ℂ) : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp]
  have hu (j : ℕ) : (x : ℂ) + j = ((x + j : ℝ) : ℂ) := by push_cast; rfl
  have hv (j : ℕ) : coord x t + (j : ℂ) = coord (x+j) t := by
    unfold coord
    push_cast
    ring
  have hm (j : ℕ) : ‖(x : ℂ) + j‖ = x + j := by
    rw [hu, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [GammaSeq, norm_div, norm_mul, hc, coord_re, ofReal_re, norm_natCast,
    Complex.norm_prod, hv, hm, Finset.prod_div_distrib]
  rw [div_div_div_comm, div_self (by positivity), one_div, inv_div]

def ratio (x t : ℝ) := ‖Gamma (coord x t)‖ / Real.Gamma x

theorem ratio_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (t : ℝ) :
    ratio x t ≤ ratio y t := by
  have hlim (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n => ‖GammaSeq (coord a t) n‖ / ‖GammaSeq (a : ℂ) n‖)
        atTop (nhds (ratio a t)) := by
    have hh := Real.Gamma_pos_of_pos ha
    have hv : ‖Gamma (a : ℂ)‖ = Real.Gamma a := by
      rw [Gamma_ofReal,norm_real,Real.norm_eq_abs,abs_of_pos hh]
    unfold ratio
    conv_rhs => rw [← hv]
    exact (GammaSeq_tendsto_Gamma _).norm.div (GammaSeq_tendsto_Gamma _).norm (by rw [hv]; exact hh.ne')
  apply le_of_tendsto_of_tendsto (hlim x hx) (hlim y (hx.trans_le hxy))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [seq_ratio hx t hn, seq_ratio (hx.trans_le hxy) t hn]
  exact Finset.prod_le_prod₀ (by intros; positivity)
    (fun j _ => fraction_mono (by positivity) (add_le_add_left hxy (j : ℝ)) t)

end QV.Vertical
