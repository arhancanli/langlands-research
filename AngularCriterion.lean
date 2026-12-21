import RayTransfer

/-! A conditional analytic criterion. Its inputs are the ray identities,
    complex growth bounds, Taylor coefficients, Hecke action, and two
    absolutely convergent Mellin formulas for one meromorphic quotient. -/
noncomputable section
open Asymptotics Filter Set
open scoped Topology
namespace QV.Angular

theorem scale_top {f : ℝ → ℂ} {A p : ℝ} (hp : 0 < p)
    (hf : f =O[atTop] (fun y => y ^ A)) :
    (fun y => f (p*y)) =O[atTop] (fun y => y ^ A) := by
  obtain ⟨C,hC⟩ := hf.bound
  have ht : Tendsto (fun y : ℝ => p*y) atTop atTop := tendsto_id.const_mul_atTop hp
  apply IsBigO.of_bound (C * ‖p^A‖)
  filter_upwards [ht.eventually hC, eventually_gt_atTop (0:ℝ)] with y he hy
  change ‖f (p*y)‖ ≤ C * ‖(p*y)^A‖ at he
  rw [Real.mul_rpow hp.le hy.le, norm_mul, ← mul_assoc] at he
  exact he

theorem defect_rapid {d : PrimeData} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (ht : ∀ a : ℝ, f =O[atTop] (fun y => y^(-a)))
    (hs : Flat (d.defect f)) : Rapid (d.defect f) := by
  have hg : ∀ p : ℝ, 0 < p → ContinuousOn (fun x => f (p*x)) (Ioi (0:ℝ)) := by
    intro p hp
    exact hf.comp (continuousOn_const.mul continuousOn_id) (fun _ hx => mul_pos hp hx)
  constructor
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    unfold PrimeData.defect
    exact ((continuousOn_const.mul hf).sub
      (continuousOn_const.mul (hg _ d.pos))).sub
      (continuousOn_const.mul (hg _ (inv_pos.mpr d.pos)))
  · intro a
    exact (((ht a).const_mul_left (d.α + d.β)).sub
      ((scale_top d.pos (ht a)).const_mul_left d.η)).sub
      ((scale_top (inv_pos.mpr d.pos) (ht a)).const_mul_left d.η⁻¹)
  · exact fun b => hs (-b)

structure ClassData (d : PrimeData) (m : ℕ) (B : ℝ) where
  D : ℝ → ℂ
  n : ℕ
  card : (n:ℂ)+1 = (d.P:ℂ)^2
  A : Fin n → ℝ → ℂ
  residues : ∀ i, Residue d m D (A i)
  hecke : ∀ y, 0 < y → d.hecke m D A y
  cont : ContinuousOn (weight m D) (Ioi 0)
  large : ∀ a : ℝ, weight m D =O[atTop] fun y => y ^ (-a)
  small : weight m D =O[𝓝[>] 0] fun y => y ^ (-B)

theorem ClassData.rapid {d : PrimeData} {m : ℕ} {B : ℝ} (c : ClassData d m B) :
    Rapid (d.defect (weight m c.D)) :=
  defect_rapid c.cont c.large (d.flat_defect c.card c.hecke fun i => (c.residues i).flat)

structure Classes where
  count : ℕ
  d : PrimeData
  m : ℕ
  B : ℝ
  classes : Fin count → ClassData d m B
  w : Fin count → ℂ → ℂ
  hw : ∀ i, Differentiable ℂ (w i)

def Classes.moments (X : Classes) : Moments where
  n := X.count
  prime := X.d
  f i := weight X.m (X.classes i).D
  w := X.w
  hw := X.hw
  rapid i := (X.classes i).rapid

theorem Classes.abs_conv (X : Classes) {s : ℂ} (hs : X.B < (shift s).re) :
    X.moments.converges s := by
  intro i
  let c := X.classes i
  exact mellinConvergent_of_isBigO_rpow
    (c.cont.locallyIntegrableOn measurableSet_Ioi) (c.large ((shift s).re + 1))
    (by linarith) c.small hs

/-- The main analytic implication, using a common denominator b. No
    holomorphy of a/b in the gap between the two half-planes is required. -/
theorem angular_criterion (X Y : Classes) {a b ε : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hbn : ∃ z, b z ≠ 0)
    (he : Differentiable ℂ ε) (T : ℝ)
    (hr : ∀ s : ℂ, T < s.re → X.moments.value s * b s = a s)
    (hl : ∀ s : ℂ, T < (1-s).re → ε s * Y.moments.value (1-s) * b s = a s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, g s * b s = a s := by
  let R := max T (X.B/2+1)
  let L := max T (Y.B/2+1)
  refine Moments.remove_poles X.moments Y.moments ha hb hbn he
    (r := ((R+1:ℝ):ℂ)) (l := (-(L:ℂ))) ?_ ?_
  · have h : ∀ᶠ s in 𝓝 ((R+1:ℝ):ℂ), R < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
    filter_upwards [h] with s hs
    refine ⟨X.abs_conv ?_, hr s ((le_max_left _ _).trans_lt hs)⟩
    simp [shift]
    linarith [show X.B/2+1 ≤ R from le_max_right _ _]
  · have h : ∀ᶠ s in 𝓝 (-(L:ℂ)), s.re < 1-L :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [h] with s hs
    have h' : L < (1-s).re := by simp; linarith
    refine ⟨Y.abs_conv ?_, hl s ((le_max_left _ _).trans_lt h')⟩
    simp [shift]
    linarith [show Y.B/2+1 ≤ L from le_max_right _ _]

end QV.Angular
