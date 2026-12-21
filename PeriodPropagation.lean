import PeriodDisc

/-! A sequence of holomorphic functions with at most exponential growth on
compact subsets and supergeometrically small successive differences on a
single open ball has a holomorphic limit on the connected domain. -/
noncomputable section
open Metric Set Filter Topology
namespace QV.Period

variable {f : ℕ → ℂ → ℂ} {U V D : Set ℂ} {A : ℝ}

theorem Rate.mono (h : Rate f U A) (hu : V ⊆ U) : Rate f V A := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n z hz => h n z (hu hz)⟩

theorem Fast.mono (h : Fast f U) (hu : V ⊆ U) : Fast f V :=
  fun _ => (h _).mono hu

def good (f : ℕ → ℂ → ℂ) (D : Set ℂ) :=
  {z : ℂ | ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ D ∧ Fast f (closedBall z r)}

theorem open_good : IsOpen (good f D) := by
  apply Metric.isOpen_iff.mpr
  rintro z ⟨r,hr,hd,hf⟩
  refine ⟨r,hr,?_⟩
  intro y hy
  rw [mem_ball] at hy
  have h : closedBall y (r-dist y z) ⊆ closedBall z r :=
    closedBall_subset_closedBall' (by linarith)
  exact ⟨_,sub_pos.mpr hy, h.trans hd, hf.mono h⟩

def LocalGrowth (f : ℕ → ℂ → ℂ) (D : Set ℂ) :=
  ∀ c : ℂ, ∀ b : ℝ, 0 < b → closedBall c b ⊆ D → ∃ A : ℝ, Rate f (closedBall c b) A

theorem closed_good (ho : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (f n) D)
    (hg : LocalGrowth f D) : closure (good f D) ∩ D ⊆ good f D := by
  rintro z ⟨hz,hzD⟩
  obtain ⟨b,hb,hbD⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hzD)
  let r := b/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.mp hz r hr
  obtain ⟨a,ha,_,hwa⟩ := hw
  have hc : closedBall w (3*r) ⊆ closedBall z b := by
    apply closedBall_subset_closedBall'
    rw [dist_comm]
    unfold r at *
    linarith
  obtain ⟨A,hA⟩ := hg w _ (by positivity) (hc.trans hbD)
  have he : Fast f (closedBall w (2*r)) :=
    propagate (lt_min ha hr) ((min_le_right _ _).trans_lt (by linarith))
      (by linarith) (fun n => (hd n).mono (hc.trans hbD))
      (hwa.mono (closedBall_subset_closedBall (min_le_left _ _))) hA
  exact ⟨r,hr,(closedBall_subset_closedBall (show r ≤ b by unfold r; linarith)).trans hbD,
    he.mono (closedBall_subset_closedBall' (by linarith))⟩

theorem propagate_domain (ho : IsOpen D) (hc : IsPreconnected D)
    (hd : ∀ n, DifferentiableOn ℂ (f n) D) (hg : LocalGrowth f D)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall z r ⊆ D)
    (h : Fast f (closedBall z r)) : D ⊆ good f D :=
  hc.subset_of_closure_inter_subset open_good
    ⟨z,hsub (mem_closedBall_self hr.le),r,hr,hsub,h⟩ (closed_good ho hd hg)

def step (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := f (n+1) z - f n z

theorem uniform_fast (h : Fast (step f) U) :
    TendstoUniformlyOn f (fun z => limUnder atTop (fun n => f n z)) atTop U := by
  obtain ⟨C,_,hC⟩ := h (-1)
  have hs : Summable (fun n : ℕ => C * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).mul_left C
  obtain ⟨g,hg⟩ := QV.Grid.uniform_of_steps (f := f) (s := U) hs (by
    filter_upwards with n
    intro z hz
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
    exact hC n z hz)
  exact hg.congr_right (fun _ hz => (hg.tendsto_at hz).limUnder_eq.symm)

theorem analytic_limit (ho : IsOpen D) (hc : IsPreconnected D)
    (hd : ∀ n, DifferentiableOn ℂ (f n) D) (hg : LocalGrowth (step f) D)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall z r ⊆ D)
    (h : Fast (step f) (closedBall z r)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have hs := propagate_domain ho hc
    (f := step f) (fun n => (hd (n+1)).sub (hd n)) hg hr hsub h
  refine ⟨fun x => limUnder atTop (fun n => f n x), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,haD,haf⟩ := hs hx
    have hB : ball x a ⊆ D := ball_subset_closedBall.trans haD
    have hloc := (uniform_fast (haf.mono ball_subset_closedBall)).tendstoLocallyUniformlyOn
    have hu := hloc.differentiableOn (Eventually.of_forall (fun n => (hd n).mono hB)) isOpen_ball
    exact (hu.differentiableAt (ball_mem_nhds x ha)).differentiableWithinAt
  · intro x hx
    obtain ⟨a,ha,_,haf⟩ := hs hx
    exact (uniform_fast haf).tendsto_at (mem_closedBall_self ha.le)

end QV.Period
