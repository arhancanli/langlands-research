import EdgeDisc

/-! The pole budget includes every distinct point with its maximum order.
A finite index set may repeat points to encode these multiplicities. -/
noncomputable section
open Complex Metric Set Finset
namespace QV.Edge
variable {ι : Type*} {R N c A : ℝ}

def weight (R : ℝ) (s : Finset ι) (p : ι → ℂ) (z : ℂ) : ℂ :=
  ∏ i ∈ s, (z-p i) / ((10*R : ℝ) : ℂ)
def budget (R : ℝ) (s : Finset ι) (p : ι → ℂ) (x : ℂ) : ℝ :=
  ∑ i ∈ s, Real.log (10*R / ‖x-p i‖)

variable {x z : ℂ} {s : Finset ι} {p : ι → ℂ}

theorem weight_bound (hr : 0 < R) (hp : ∀ i ∈ s, ‖x-p i‖ ≤ 5*R)
    (hz : ‖z-x‖ ≤ 4*R) : ‖weight R s p z‖ ≤ 1 := by
  unfold weight
  rw [norm_prod]
  apply (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun i _ => norm_nonneg _) ?_).trans_eq (by simp)
  intro i hi
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 10*R)]
  apply (div_le_one (by positivity)).mpr
  have hu := norm_sub_le_norm_sub_add_norm_sub z x (p i)
  linarith [hp i hi]

theorem weight_value (hr : 0 < R) (hp : ∀ i ∈ s, x ≠ p i) :
    ‖weight R s p x‖ = Real.exp (-budget R s p x) := by
  unfold weight budget
  rw [norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro i hi
  have hx : 0 < ‖x-p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp i hi))
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 10*R)]

theorem mass (hr : 0 < R) (hn : 1 < N) {f : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0) (hp : ∀ i ∈ s, x ≠ p i)
    (hx : ‖x-z‖ = R)
    (hd : DifferentiableOn ℂ f (closedBall z (far R N)))
    (hi : ∀ y ∈ closedBall z (near R N), ‖f y‖ ≤ Real.exp (-c*N))
    (ho : ∀ y ∈ closedBall z (far R N), ‖f y‖ ≤ Real.exp (A*N^2))
    (he : f x = a * weight R s p x) :
    c*N - c/N - A + Real.log ‖a‖ ≤ budget R s p x := by
  have hu := boundary hr hn hx hd hi ho
  rw [he, norm_mul, weight_value hr hp] at hu
  have h := Real.log_le_log (mul_pos (norm_pos_iff.mpr ha) (Real.exp_pos _)) hu
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h
  linarith

theorem forcing {r B : ℝ} (hr : 0 < r)
    (h : B ≤ budget R s p x) (hs : (s.card:ℝ) * Real.log (10*R/r) < B)
    (hR : 0 < R) :
    ∃ i ∈ s, ‖x-p i‖ < r := by
  by_contra! he
  have hle : budget R s p x ≤ (s.card:ℝ) * Real.log (10*R/r) := by
    unfold budget
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    have hp := hr.trans_le (he i hi)
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hr (he i hi))
  linarith

end QV.Edge
