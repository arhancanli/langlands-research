import GridTensor
import GridScale
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! From estimates on sampled Taylor data to uniform convergence of a dyadic
sequence. The Taylor expansion itself enters through Sampled. -/
noncomputable section
open Matrix Filter Topology Set
namespace QV.Grid

def order (D B j : ℕ) := (B+j+1)*D+j+1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X E : Type*} [NormedAddCommGroup E]

/-- One coordinate derivative of order j is bounded by its scaled polynomial
coefficient, with K absorbing factorials. Input bounds are given for grid
samples and Taylor remainders, uniformly in the base point. -/
def Sampled (f : ℕ → X → E) (s : Set X) (D B j : ℕ) (k : ι → Fin (order D B j))
    (K M : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x ∈ s,
  let q : ℝ := gridSize (B+j+1) n
  let t := height n
  ∃ (u : ι → ℝ) (p b : (ι → Fin (order D B j)) → ℂ),
    u ∈ Icc 0 1 ∧
    (∀ r, ‖b r‖ ≤ M * (q^B / t)) ∧
    (∀ r, ‖(evalGrid (order D B j) u *ᵥ p) r - b r‖ ≤ M * (t^D / q^(order D B j))) ∧
    ‖f (n+1) x - f n x‖ ≤ K * q^j * ‖p k‖

theorem sampled_majorant {f : ℕ → X → E} {s : Set X}
    {D B j : ℕ} {k : ι → Fin (order D B j)} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : Sampled f s D B j k K M) :
    ∃ w : ℕ → ℝ, Summable w ∧
      ∀ᶠ n in atTop, ∀ x ∈ s, ‖f (n+1) x - f n x‖ ≤ w n := by
  obtain ⟨C,hC,hc⟩ := uniform_grid_bound k
  let c := K*C*M*(1 + (2:ℝ)^((B+j+1)*D))
  refine ⟨fun n => c * (gridSize (B+j+1) n : ℝ)⁻¹,
    (size_summable (A := B+j+1) (by omega)).mul_left c, ?_⟩
  filter_upwards [h] with n hn
  intro x hx
  let q : ℝ := gridSize (B+j+1) n
  let t := height n
  have hq : 0 < q := size_pos _ _
  have ht : 0 < t := height_pos _
  obtain ⟨u,p,b,hu,hb,he,hf⟩ := hn x hx
  have hval : ∀ r, ‖(evalGrid (order D B j) u *ᵥ p) r‖ ≤
      M * (q^B / t + t^D / q^(order D B j)) := by
    intro r
    rw [mul_add, add_comm]
    exact (norm_le_norm_sub_add _ (b r)).trans (add_le_add (he r) (hb r))
  have hp := hc u hu p _ (by positivity) hval
  refine hf.trans ?_
  calc
    _ ≤ K * q^j * (C * (M * (q^B/t + t^D / q^(order D B j)))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = K*C*M * (q^j * (q^B / t + t^D / q^(order D B j))) := by ring
    _ ≤ K*C*M * ((1 + (2:ℝ)^((B+j+1)*D)) * q⁻¹) :=
        mul_le_mul_of_nonneg_left (dyadic_bound n D B j) (by positivity)
    _ = c * q⁻¹ := by unfold c; ring

variable [CompleteSpace E]

theorem uniform_of_steps {f : ℕ → X → E} {s : Set X}
    {w : ℕ → ℝ} (hw : Summable w)
    (h : ∀ᶠ n in atTop, ∀ x ∈ s, ‖f (n+1) x - f n x‖ ≤ w n) :
    ∃ g, TendstoUniformlyOn f g atTop s := by
  let d := fun n x => f (n+1) x - f n x
  have hu := tendstoUniformlyOn_tsum_nat_eventually (f := d) (s := s) hw h
  refine ⟨fun x => (∑' n, d n x) + f 0 x, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  intro x hx
  have he : (∑ i ∈ Finset.range n, d i x) = f n x - f 0 x :=
    Finset.sum_range_sub (fun i => f i x) n
  have h' := hn x hx
  rw [he, dist_eq_norm] at h'
  rw [dist_eq_norm]
  convert h' using 2
  abel

theorem grid_uniform {f : ℕ → X → E} {s : Set X}
    {D B j : ℕ} {k : ι → Fin (order D B j)} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : Sampled f s D B j k K M) : ∃ g, TendstoUniformlyOn f g atTop s := by
  obtain ⟨w,hw,hf⟩ := sampled_majorant hK hM h
  exact uniform_of_steps hw hf

theorem grid_differentiable [NormedSpace ℝ E] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → Y → E} {df : ℕ → Y → Y →L[ℝ] E} {s : Set Y} (hs : IsOpen s)
    (hf : ∀ n, ∀ x ∈ s, HasFDerivAt (f n) (df n x) x)
    {D B j D' B' j' : ℕ} {k : ι → Fin (order D B j)} {k' : ι → Fin (order D' B' j')}
    {K M K' M' : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hK' : 0 ≤ K') (hM' : 0 ≤ M')
    (h : Sampled f s D B j k K M) (h' : Sampled df s D' B' j' k' K' M') :
    ∃ g dg, TendstoUniformlyOn f g atTop s ∧ TendstoUniformlyOn df dg atTop s ∧
      ∀ x ∈ s, HasFDerivAt g (dg x) x := by
  obtain ⟨g,hg⟩ := grid_uniform hK hM h
  obtain ⟨dg,hdg⟩ := grid_uniform hK' hM' h'
  exact ⟨g,dg,hg,hdg, fun _ hx =>
    hasFDerivAt_of_tendstoUniformlyOn hs hdg hf (fun _ h => hg.tendsto_at h) hx⟩

end QV.Grid
