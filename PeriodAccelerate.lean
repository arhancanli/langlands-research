import PeriodFilter
/-! All-orders asymptotic expansions on one disc give analytic continuation
under exponential growth on compact sets of a connected open domain. -/
noncomputable section
open Filter Set Metric Topology
namespace QV.Period

variable {q : ℕ → ℝ} {r : ℝ} {f : Seq} {F : ℂ → ℂ} {U D : Set ℂ}

theorem Rate.weaken {A B : ℝ} (hf : Rate f U A) (hab : A ≤ B) : Rate f U B := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun n z hz => (h n z hz).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hab (by positivity))) hC.le)⟩

theorem Rate.difference {A : ℝ} (hf : Rate f U A) : Rate (step f) U A := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C*(Real.exp A + 1), by positivity, ?_⟩
  intro n z hz
  refine (norm_sub_le _ _).trans ((add_le_add (h (n+1) z hz) (h n z hz)).trans ?_)
  rw [Nat.cast_add, Nat.cast_one, mul_add A, mul_one, Real.exp_add]
  exact le_of_eq (by ring)

theorem Rate.accel {A B : ℝ} (hf : Rate f U A) (hq : Ratios q r)
    (hB : 0 < B) (hBA : Real.exp A+1 ≤ B*(1-r)) :
    Rate (accelerated q f) U (A + Real.log B) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  intro n z hz
  refine (blend_estimate hq hC hB hBA h n n z hz).trans ?_
  rw [add_mul, Real.exp_add, mul_comm (Real.log B), Real.exp_nat_mul, Real.exp_log hB]
  exact le_of_eq (by ring)

theorem rate_of_tail (hU : IsCompact U) (hf : ∀ n, ContinuousOn (f n) U)
    {g : Seq} {A : ℝ} (hg : Rate g U A) (J : ℕ)
    (h : ∀ n ≥ J, f n = g n) : Rate f U A := by
  obtain ⟨C,hC,hc⟩ := hg
  suffices ∀ j : ℕ, (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, j ≤ n →
      ∀ z ∈ U, ‖f n z‖ ≤ B*Real.exp (A*n)) → Rate f U A by
    apply this J
    exact ⟨C,hC,fun n hn => by rw [h n hn]; exact hc n⟩
  intro j
  induction j with
  | zero =>
    rintro ⟨B,hB,hb⟩
    exact ⟨B,hB,fun n => hb n (Nat.zero_le n)⟩
  | succ j ih =>
    rintro ⟨B,hB,hb⟩
    obtain ⟨b,hb'⟩ := hU.exists_bound_of_continuousOn (hf j)
    apply ih
    refine ⟨max B (b / Real.exp (A*j)),hB.trans_le (le_max_left _ _),?_⟩
    intro n hn z hz
    rcases Nat.eq_or_lt_of_le hn with rfl | hn'
    · exact (hb' z hz).trans ((div_le_iff₀ (Real.exp_pos _)).mp (le_max_right _ _))
    · exact (hb n hn' z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Each negative rate can be reached with some finite truncation. -/
def Expansion (q : ℕ → ℝ) (f : Seq) (F : ℂ → ℂ) (U : Set ℂ) :=
  ∀ A : ℝ, A ≤ 0 → ∃ (c : ℕ → ℂ → ℂ) (J : ℕ),
    Rate (f - ((fun _ => F) + ∑ j ∈ Finset.range J, mode (q j) (c j))) U A

theorem accelerated_fast (hU : IsCompact U)
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) (hF : ContinuousOn F U)
    (hq : Ratios q r) (h : Expansion q f F U) :
    Fast (accelerated q f - (fun _ => F)) U := by
  intro L
  let B := 2/(1-r)
  have hr : 0 < 1-r := sub_pos.mpr hq.small
  have hB : 0 < B := by unfold B; positivity
  let A := min 0 (L - Real.log B)
  have hA : A ≤ 0 := min_le_left _ _
  have hBA : Real.exp A+1 ≤ B*(1-r) := by
    unfold B
    rw [div_mul_cancel₀ _ hr.ne']
    linarith [Real.exp_le_one_iff.mpr hA]
  obtain ⟨c,J,hc⟩ := h A hA
  have hlo : A+Real.log B ≤ L := le_sub_iff_add_le.mp (min_le_right _ _)
  refine rate_of_tail hU (fun n => (blend_holo q hd n n).continuousOn.sub hF)
    ((hc.accel hq hB hBA).weaken hlo) J ?_
  intro n hn
  unfold accelerated
  rw [blend_sub, blend_polynomial hq c F hn]
  rfl

theorem accelerated_growth (hq : Ratios q r) (hg : LocalGrowth f D) :
    LocalGrowth (step (accelerated q f)) D := by
  intro c b hb hsub
  obtain ⟨A,hA⟩ := hg c b hb hsub
  have h : 0 < 1-r := sub_pos.mpr hq.small
  let B := (Real.exp A + 1)/(1-r)
  have hB : 0 < B := by unfold B; positivity
  exact ⟨_,(hA.accel hq hB (by unfold B; rw [div_mul_cancel₀ _ h.ne'])).difference⟩

theorem exp_decay_zero (h : Fast f U) (z : ℂ) (hz : z ∈ U) :
    Tendsto (fun n => f n z) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h (-1)
  have hh : Tendsto (fun n : ℕ => C*Real.exp (-1)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).const_mul C
  refine squeeze_zero_norm (fun n => ?_) hh
  rw [← Real.exp_nat_mul, mul_comm (n:ℝ)]
  exact hC n z hz

/-- Conditional on the expansion and the growth of the unaccelerated
sequence. Neither analyticity nor a growth assumption on F is imposed outside
the original closed disc. -/
theorem continuation_from_expansion (ho : IsOpen D) (hc : IsPreconnected D)
    (hq : Ratios q r) (hd : ∀ n, DifferentiableOn ℂ (f n) D)
    (hg : LocalGrowth f D) {c : ℂ} {b : ℝ} (hb : 0 < b) (hsub : closedBall c b ⊆ D)
    (hF : ContinuousOn F (closedBall c b)) (h : Expansion q f F (closedBall c b)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ EqOn g F (closedBall c b) := by
  have hu := accelerated_fast (isCompact_closedBall c b)
    (fun n => (hd n).mono hsub) hF hq h
  have hs : Fast (step (accelerated q f)) (closedBall c b) := by
    intro A
    have hstep : step (accelerated q f - (fun _ => F)) = step (accelerated q f) := by
      funext n z
      simp only [step, Pi.sub_apply]
      abel
    exact hstep ▸ (hu A).difference
  obtain ⟨g,hgd,hgt⟩ := analytic_limit ho hc (f := accelerated q f)
    (fun n => blend_holo q hd n n) (accelerated_growth hq hg) hb hsub hs
  refine ⟨g,hgd,?_⟩
  intro z hz
  have he := exp_decay_zero hu z hz
  have hlim := (hgt z (hsub hz)).sub (tendsto_const_nhds (x := F z))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim he)

end QV.Period
