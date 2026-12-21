import OrbitPhase

noncomputable section
open Finset

namespace QV.Orbit

theorem e_bound (t : ℝ) : ‖e t - 1‖ ≤ |t| := by
  rw [e, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs t)

def amplitude (x y r : ℝ) (c : ℤ) := max (|x| * r ^ (-c)) (|y| * r ^ c)

theorem jump_bound {x y r : ℝ} (hr : 0 < r) (c : ℤ)
    (he : ∀ j : ℤ, e (x * r ^ (-j)) = e (y * r ^ j)) (j : ℤ) :
    ‖jump x r j‖ ≤ amplitude x y r c * r ^ (j-c).natAbs := by
  rcases le_total c j with h | h
  · rw [jump, he]
    refine (e_bound _).trans ?_
    rw [abs_mul, abs_of_pos (zpow_pos hr _)]
    refine le_trans (b := (|y| * r ^ c) * r ^ (j-c).natAbs) ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hr.ne', Int.natAbs_of_nonneg (by omega),
      add_sub_cancel]
  · refine (e_bound _).trans ?_
    rw [abs_mul, abs_of_pos (zpow_pos hr _)]
    refine le_trans (b := (|x| * r ^ (-c)) * r ^ (j-c).natAbs) ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hr.ne', show -c + ((j-c).natAbs:ℤ) = -j by omega]

/-- Choosing the nearest integer in log scale costs only a single power of
the unit in the squared amplitude. -/
theorem choose_center {x y r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℤ, amplitude x y r c ^ 2 ≤ |x*y| / r := by
  have hx' := abs_pos.mpr hx
  have hy' := abs_pos.mpr hy
  have hlt : 1 < (r^2)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨n,hn,hn'⟩ := exists_mem_Ico_zpow (show 0 < |x| / (|y| * r) by positivity) hlt
  refine ⟨-n, ?_⟩
  have he : ((r^2)⁻¹) ^ n = (r ^ (-n)) ^ 2 := by
    rw [inv_zpow, ← zpow_neg, ← zpow_natCast r 2, ← zpow_mul, ← zpow_natCast (r ^ (-n)) 2,
        ← zpow_mul, mul_comm]
  rw [zpow_add₀ (by positivity), zpow_one, he] at hn'
  rw [he] at hn
  let t := r ^ (-n)
  have ht : 0 < t := zpow_pos hr _
  have h1 : t ^ 2 ≤ |x| / (|y| * r) := hn
  have h2 : |x| / (|y| * r) < t^2 * (r ^ 2)⁻¹ := hn'
  rw [amplitude, zpow_neg r (-n), abs_mul]
  change max (|x| * t⁻¹) (|y| * t) ^ 2 ≤ |x| * |y| / r
  rcases le_total (|x| * t⁻¹) (|y| * t) with h | h
  · rw [max_eq_right h]
    field_simp at h1 ⊢
    nlinarith
  · rw [max_eq_left h]
    field_simp at h2 ⊢
    nlinarith

/-- The quantitative orbit formula. The only arithmetic hypothesis is
integrality of the trace after scaling the two coordinates by opposite units. -/
theorem real_quadratic_bound {x y r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : 0 < r) (hr' : r < 1) {n : ℕ} (hn : 0 < n)
    (ht : ∀ j : ℤ, ∃ k : ℤ, x * r ^ (-j) - y * r ^ j = k * (2 * Real.pi)) :
    ‖(∑ a ∈ range n, e (angle x y r n a)) - n - ∑' j, jump x r j -
      ∑' j, jump x r j * jump x r (j - n)‖ ≤ |x*y| / r * tail r (2*n) := by
  obtain ⟨c,hc⟩ := choose_center hx hy hr hr'
  have he := compatible ht
  have hu : ∀ j, ‖1 + jump x r j‖ = 1 := by
    intro j
    rw [jump, add_sub_cancel, e, Complex.norm_exp_ofReal_mul_I]
  have h := correlation_bound hr.le hr' hu (jump_bound hr c he) hn
    (P := fun a => e (angle x y r n a)) (fun _ ha => lift_phase hr.le hr' ha he)
  refine h.trans (mul_le_mul_of_nonneg_right hc ?_)
  have : 0 < 1 - r := by linarith
  have : 0 < 1 - r^2 := by nlinarith
  unfold tail
  positivity

end QV.Orbit
