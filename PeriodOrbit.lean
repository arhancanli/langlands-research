import PeriodDisc

/-! Two-height mixed differences and the analytic series in Section 4.
Normalize the logarithmic period to one in the bilateral convergence lemma. -/
noncomputable section
open Filter Metric Topology Set Complex
namespace QV.Period

def delta (l : ℝ) (Z : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) :=
  Z n x - Z (n+1) (x+l) - Z (n+1) (x-l) + Z (n+2) x

theorem endpoint_cancel (l : ℝ) (Z E : ℤ → ℝ → ℂ) (B C : ℝ → ℂ)
    (h : ∀ n x, Z n x = B (x-n*l) + C (-x-n*l) + E n x) :
    delta l Z = delta l E := by
  funext n x
  unfold delta
  simp only [h, Int.cast_add, Int.cast_one, Int.cast_ofNat]
  ring_nf

theorem endpoints_bound (l : ℝ) (E : ℤ → ℝ → ℂ) {n : ℤ} {x r : ℝ}
    (ha : ‖E n x‖ ≤ r) (hb : ‖E (n+1) (x+l)‖ ≤ r)
    (hc : ‖E (n+1) (x-l)‖ ≤ r) (hd : ‖E (n+2) x‖ ≤ r) :
    ‖delta l E n x‖ ≤ 4*r := by
  unfold delta
  have h := (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans
       (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc)) hd)
  exact h.trans (by linarith)

def series (a : ℤ → ℂ) (w : ℂ) := ∑' n : ℤ, exp (-(n:ℂ)*w)*a n

def TwoTails (a : ℤ → ℂ) : Prop :=
  (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
     ‖a n‖ ≤ C * Real.exp (δ*n)) ∧
  (∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a (-(n:ℤ))‖ ≤ C * Real.exp (-A*n))

theorem series_majorant {a : ℤ → ℂ} (h : TwoTails a) {w : ℂ} (hw : 0 < w.re) :
    ∃ u : ℤ → ℝ, Summable u ∧
    ∀ n : ℤ, ∀ z ∈ ball w (w.re/2), ‖exp (-(n:ℂ)*z)*a n‖ ≤ u n := by
  let d := w.re/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,hB,hb⟩ := h.1 d hd
  obtain ⟨C,hC,hc⟩ := h.2 (2*w.re)
  let u := fun n : ℤ => (B+C)*Real.exp (-(d*|(n:ℝ)|))
  have hu : Summable (fun n : ℕ => (B+C)*Real.exp (-d)^n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left _
  refine ⟨u,?_,?_⟩
  · apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · convert hu using 1
      funext n
      simp [u,abs_of_nonneg,← Real.exp_nat_mul,mul_comm]
    · convert hu using 1
      funext n
      simp [u,abs_of_nonneg,← Real.exp_nat_mul,mul_comm]
  intro n z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hz' := abs_lt.mp ((abs_re_le_norm (z-w)).trans_lt hz)
  rw [sub_re] at hz'
  have hpos : d-z.re ≤ -d := by unfold d; linarith
  have hneg : z.re-2*w.re ≤ -d := by unfold d; linarith
  rw [norm_mul, norm_exp]
  rcases le_or_gt 0 n with hn|hn
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine (mul_le_mul_of_nonneg_left (hb j) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    unfold u
    simp only [Int.cast_natCast, neg_mul, neg_re, mul_re, natCast_re, natCast_im, zero_mul,
      sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α := ℝ) j)]))
        (Real.exp_pos _).le (by linarith)
  · obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
    have he : n = -(j:ℤ) := by omega
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hc j) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    unfold u
    simp only [Int.cast_neg, Int.cast_natCast, neg_neg, mul_re, natCast_re, natCast_im, zero_mul,
      sub_zero, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hneg (Nat.cast_nonneg (α := ℝ) j)]))
        (Real.exp_pos _).le (by linarith)

theorem series_holo {a : ℤ → ℂ} (h : TwoTails a) :
    DifferentiableOn ℂ (series a) {z | 0 < z.re} := by
  intro w hw
  obtain ⟨u,hu,hb⟩ := series_majorant h hw
  have ht := tendstoUniformlyOn_tsum (f := fun n : ℤ => fun z : ℂ => exp (-(n:ℂ)*z)*a n) hu hb
  have hD := ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun s => DifferentiableOn.fun_sum (fun i _ =>
      (show Differentiable ℂ (fun z : ℂ => exp (-(i:ℂ)*z)*a i) by fun_prop).differentiableOn)))
    isOpen_ball
  exact (hD.differentiableAt
    (ball_mem_nhds w (half_pos (show 0 < w.re from hw)))).differentiableWithinAt

theorem shift_series {a : ℤ → ℂ} {w : ℂ}
    (h : Summable (fun n : ℤ => exp (-(n:ℂ)*w)*a n)) (j : ℤ) :
    series (fun n => a (n+j)) w = exp ((j:ℂ)*w)*series a w := by
  unfold series
  rw [← h.tsum_mul_left, ← (Equiv.addRight j).tsum_eq
    (fun n : ℤ => exp ((j:ℂ)*w)*(exp (-(n:ℂ)*w)*a n))]
  apply tsum_congr
  intro n
  change _ = exp ((j:ℂ)*w)*(exp (-((n+j:ℤ):ℂ)*w)*a (n+j))
  rw [← mul_assoc, ← exp_add, Int.cast_add]
  ring_nf

end QV.Period
