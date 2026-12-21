import MomentProject

/-! A nonzero beta moment with a fixed imaginary argument cannot decay
geometrically as its other parameter tends to infinity. -/
noncomputable section
open QV.Moment Complex Finset Filter Topology
namespace QV.Pole

theorem slow_growth {u : ℕ → ℝ} {ρ C σ : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hρ : 0 ≤ ρ) (hσ : ρ < σ)
    (hg : ∀ n, u n ≤ C*ρ^n) (N : ℕ)
    (hl : ∀ n ≥ N, σ*u n ≤ u (n+1)) : u N = 0 := by
  have hs := hρ.trans_lt hσ
  have hd : ∀ m : ℕ, σ^m*u N ≤ u (N+m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih hs.le).trans (hl _ (Nat.le_add_right _ _))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hs.le)
    ((div_lt_one hs).mpr hσ)).const_mul (C*ρ^N)
  rw [mul_zero] at ht
  refine le_antisymm (ge_of_tendsto ht ?_) (hu _)
  filter_upwards with m
  have h := (hd m).trans (hg _)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs _), mul_comm (u N)]
  rw [pow_add, ← mul_assoc] at h
  exact h

theorem ratio {s : ℂ} (hs : s.re = 0) (n : ℕ) :
    (s+1+(n+1:ℂ))*moment s (n+1) = (n+1:ℂ)*moment s n := by
  · rw [moment_formula hs, moment_formula hs, prod_range_succ, Nat.factorial_succ]
    have hx : s + 1 + (n+1:ℂ) ≠ 0 := by
      intro he
      have hh : (s + 1 + (n+1:ℂ)).re = 0 := by rw [he]; simp
      simp [hs] at hh
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    push_cast
    rw [← div_div, mul_div_cancel₀ _ hx, mul_div_assoc]


theorem ratio_bound {s : ℂ} (hs : s.re = 0) (n : ℕ) (c : ℂ) :
    (n+1:ℝ)*‖c * moment s n‖ ≤ (‖s‖+2+n)*‖c * moment s (n+1)‖ := by
  have he : (s+1+(n+1:ℂ))*(c * moment s (n+1)) = (n+1:ℂ)*(c * moment s n) := by
    rw [mul_left_comm, ratio hs n, mul_left_comm]
  have hn := congrArg norm he
  rw [norm_mul, norm_mul (n+1:ℂ), show (n+1:ℂ) = ((n+1:ℝ):ℂ) by push_cast; rfl,
    norm_real, Real.norm_of_nonneg (by positivity)] at hn
  rw [← hn]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [ofReal_add, ofReal_natCast, ofReal_one]
  have h := (norm_add_le (s+1) (n+1:ℂ)).trans
    (add_le_add (norm_add_le s 1) (norm_add_le (n:ℂ) 1))
  simp only [norm_natCast, norm_one] at h
  linarith

theorem beta_rigid {s c : ℂ} (hs : s.re = 0) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hu : ρ < 1)
    (hg : ∀ n : ℕ, ‖c * moment s n‖ ≤ C*ρ^n) : c = 0 := by
  let σ := (ρ+1)/2
  have hσ : ρ < σ := by unfold σ; linarith
  have hσ' : 0 < 1-σ := by unfold σ; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((σ*(‖s‖+2)-1)/(1-σ))
  rw [div_lt_iff₀ hσ'] at hN
  have he : ‖c * moment s N‖ = 0 := by
    apply slow_growth (u:=fun n => ‖c * moment s n‖) (fun _ => norm_nonneg _) hρ hσ hg
    intro n hn
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have hl : (‖s‖+2+n)*σ ≤ n+1 := by
      linarith [mul_le_mul_of_nonneg_right hn' hσ'.le]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ‖s‖+2+n)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (ratio_bound hs n c)
  exact (mul_eq_zero.mp (norm_eq_zero.mp he)).resolve_right (moment_ne hs _)

end QV.Pole
