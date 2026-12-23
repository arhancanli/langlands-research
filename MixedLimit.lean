import MixedBudget

noncomputable section
namespace QV.Mixed

open Filter
open scoped Topology

theorem fourth_small (s e c x : ℝ) (hs : 0 < s) (he : 0 < e)
    (h : c/e^4 < s) (hb : x^4 ≤ c*s^3) : x < s*e := by
  by_contra! hf
  have h1 := pow_le_pow_left₀ (mul_pos hs he).le hf 4
  have h2 := (div_lt_iff₀ (pow_pos he 4)).mp h
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hs 3)
  exact (not_lt_of_ge (h1.trans hb)) (by
    calc
      c*s^3 < s*e^4*s^3 := h3
      _ = _ := by ring)

theorem small_error (f g : ℂ) (s e : ℝ) (hs : 0 < s)
    (hg : ‖g‖ < s*(e/2)) (hb : ‖g-s*f‖ < s*(e/2)) : ‖f‖ < e := by
  have h1 : ‖(s:ℂ)*f‖ ≤ ‖g‖ + ‖g-s*f‖ := by
    simpa using norm_sub_le g (g-s*f)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at h1
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith

/-- A centered family of tests with fourth moment growing at most
cubically in its mass removes the mixed trace. -/
theorem weighted_limit {α : Type*} {l : Filter α} (f : α → ℂ) (c : ℝ)
    (tests : ∀ t : ℝ, ∃ s : ℝ, t < s ∧ ∃ g : α → ℂ, Tendsto g l (𝓝 0) ∧
      ∀ᶠ n in l, ‖g n - s*f n‖^4 ≤ c*s^3) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨s,hs,g,hg,hz⟩ := tests (max 0 (c/(e/2)^4))
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs
  have he' : 0 < e/2 := half_pos he
  filter_upwards [hz,Metric.tendsto_nhds.mp hg _ (mul_pos hs0 he')] with n hb hk
  rw [dist_zero_right] at hk ⊢
  exact small_error _ _ _ _ hs0 hk
    (fourth_small _ _ _ _ hs0 he' ((le_max_right _ _).trans_lt hs) hb)

end QV.Mixed
