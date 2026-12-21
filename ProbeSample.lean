import MomentReach

/-! Sufficient sampling estimates for the lattice projections.
The Fourier estimates of the integrand are inputs. -/
noncomputable section
open Filter Set Metric Topology
namespace QV.Probe
open QV.Period
variable {f : Seq} {U D : Set ℂ} {B : ℝ} {F : ℂ → ℂ}

def Samples (u : ℕ → ℝ) (B : ℝ) (f : Seq) (F : ℂ → ℂ) (U : Set ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), ∀ z ∈ U, ∀ j : ℕ, 3 ≤ j →
    ‖f n z-F z‖ ≤ C*Real.exp (B*(j+1:ℝ)^2 - u n*j)

theorem fast_samples (h : Samples (fun n => n) B f F U) :
    Fast (f - fun _ => F) U := by
  intro A
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨j,hj⟩ := exists_nat_gt (-A)
  let k := j+3
  have hk : -A ≤ (k:ℝ) := by unfold k; push_cast; linarith
  refine ⟨C*Real.exp (B*(k+1:ℝ)^2),by positivity,fun n z hz => ?_⟩
  refine (h n z hz k (by unfold k; omega)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) n)]

theorem sample_extension (ho : IsOpen D) (hc : IsPreconnected D)
    (hd : ∀ n, DifferentiableOn ℂ (f n) D) (hg : LocalGrowth f D)
    {c : ℂ} {b : ℝ} (hb : 0 < b) (hsub : closedBall c b ⊆ D)
    (h : Samples (fun n => n) B f F (closedBall c b)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ EqOn g F (closedBall c b) := by
  have he := fast_samples h
  have hstep : step (f - (fun _ => F)) = step f := by
    funext n z
    simp only [step, Pi.sub_apply]
    abel
  have hs : Fast (step f) (closedBall c b) := fun A => hstep ▸ (he A).difference
  have hg' : LocalGrowth (step f) D := by
    intro z r hr hz
    obtain ⟨A,hA⟩ := hg z r hr hz
    exact ⟨A,hA.difference⟩
  obtain ⟨g,hgd,hgt⟩ := analytic_limit ho hc hd hg' hb hsub hs
  refine ⟨g,hgd,?_⟩
  intro z hz
  have hlim := (hgt z (hsub hz)).sub (tendsto_const_nhds (x := F z))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim (exp_decay_zero he z hz))

theorem choose_order (hB : 0 < B) {u : ℝ} (hu : 0 ≤ u) :
    ∃ j : ℕ, 3 ≤ j ∧ B*(j+1:ℝ)^2-u*j ≤ 24*B - (1/(8*B))*u^2 := by
  let t := u/(2*B)
  let k := ⌊t⌋₊
  have ht : 0 ≤ t := by unfold t; positivity
  have hk : (k:ℝ) ≤ t := Nat.floor_le ht
  have hk' : t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hu' : u = 2*B*t := (mul_div_cancel₀ _ (by positivity : 2*B ≠ 0)).symm
  refine ⟨k+3,by omega,?_⟩
  push_cast
  have h0 : ((k:ℝ)+3+1)^2 ≤ (t+4)^2 := by gcongr ?_ ^ 2; linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hB.le
  have h2 := mul_le_mul_of_nonneg_left (show t+2 ≤ (k:ℝ)+3 by linarith) hu
  have h3 : 1/(8*B)*u^2 = B/2*t^2 := by rw [hu']; field_simp; ring
  rw [h3]
  refine (sub_le_sub h1 h2).trans ?_
  rw [hu']
  linarith [mul_nonneg hB.le (sq_nonneg (t-4))]

theorem rate_samples (hB : 0 < B)
    (h : Samples (fun n => Real.sqrt n) B f F U) :
    Rate (step f) U (-(1/(8*B))) := by
  have hstep : step (f - (fun _ => F)) = step f := by
    funext n z
    simp only [step, Pi.sub_apply]
    abel
  rw [← hstep]
  apply Rate.difference
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*Real.exp (24*B),by positivity, fun n z hz => ?_⟩
  obtain ⟨j,hj,hb⟩ := choose_order hB (Real.sqrt_nonneg (n:ℝ))
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hb
  refine (h n z hz j hj).trans ?_
  rw [mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hC.le

theorem common_extension {ι : Type*} {g : ι → Seq} {L : ι → ℂ → ℂ}
    (hB : 0 < B) (hd : ∀ i n, DifferentiableOn ℂ (g i n) D)
    (ho : IsOpen D) (hD : IsPreconnected D) (hU : IsOpen U) (hs : (D ∩ U).Nonempty)
    (hg : ∀ c b, 0 < b → closedBall c b ⊆ D →
            ∃ A : ℝ, ∀ i, Rate (g i) (closedBall c b) A)
    (h : ∀ c b, 0 < b → closedBall c b ⊆ U →
           ∀ i, Samples (fun n => Real.sqrt n) B (g i) (L i) (closedBall c b))
    (he : FamilyReach g U D) : D ⊆ U := by
  apply reach_domain (by positivity : 0 < 1/(8*B)) hd ho hD hU hs _ _ he
  · intro c b hb hc
    obtain ⟨A,hA⟩ := hg c b hb hc
    exact ⟨A, fun i => (hA i).difference⟩
  · exact fun c b hb hc i => rate_samples hB (h c b hb hc i)
end QV.Probe
