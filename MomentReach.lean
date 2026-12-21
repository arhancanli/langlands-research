import PeriodAccelerate
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A common nonzero rate of geometric convergence can be restored on
every compact region where all the meromorphic target functions are regular.
This suffices for propagation with exponentially growing input. -/
noncomputable section
open Metric Set Filter Topology
namespace QV.Period
variable {ι : Type*} {D U : Set ℂ}

theorem fixed_rate_push {a M A c : ℝ}
    (ha : 0 < a) (hm : 4 < M) (hA : 0 ≤ A) (hc : 0 < c)
    (hlog : 2*(A+c)*Real.log 4 ≤ c*Real.log M)
    {f : Seq} {z : ℂ} (hd : ∀ n, DifferentiableOn ℂ (f n) (closedBall z (M*a)))
    (hin : Rate f (closedBall z a) (-c))
    (hout : Rate f (closedBall z (M*a)) A) :
    Rate f (closedBall z (4*a)) (-c/2) := by
  obtain ⟨P,hP,hp⟩ := hin
  obtain ⟨Q,hQ,hq⟩ := hout
  let C := max P Q
  have hC : 0 < C := hP.trans_le (le_max_left _ _)
  have hma : 4*a < M*a := mul_lt_mul_of_pos_right hm ha
  have hma' : a < M*a := by linarith
  refine ⟨C,hC,?_⟩
  intro n x hx
  have hpa : ∀ y ∈ closedBall z a, ‖f n y‖ ≤ C*Real.exp (-c*n) :=
    fun y hy => (hp n y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hqb : ∀ y ∈ closedBall z (M*a), ‖f n y‖ ≤ C*Real.exp (A*n) :=
    fun y hy => (hq n y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [mem_closedBall, dist_eq_norm] at hx
  rcases le_or_gt ‖x-z‖ a with h|h
  · refine (hpa x (by rwa [mem_closedBall, dist_eq_norm])).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hC.le
  · have hh : Real.log (M*a) - Real.log a = Real.log M := by
      rw [Real.log_mul (by linarith : M ≠ 0) ha.ne', add_sub_cancel_right]
    have he := three_bound _ z ha hma' (hd n) hpa hqb x h (hx.trans hma.le)
    dsimp only at he
    rw [hh] at he
    refine he.trans (combine_rates hC ?_ n)
    have hl : 0 < Real.log M := Real.log_pos (by linarith)
    have hxu := Real.log_le_log (ha.trans h) hx
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) ha.ne'] at hxu
    have h0 := mul_le_mul_of_nonneg_left
      (show Real.log ‖x-z‖ - Real.log a ≤ Real.log 4 by linarith)
      (show (0:ℝ) ≤ 2*(A+c) by linarith)
    have he' : (2*(A+c)) * ((Real.log ‖x-z‖ - Real.log a)/Real.log M) ≤ c := by
      rw [← mul_div_assoc, div_le_iff₀ hl]
      exact h0.trans hlog
    linarith

theorem choose_factor (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 4 < M ∧ 2*(A+c)*Real.log 4 ≤ c*Real.log M := by
  let a := max (Real.log 4 + 1) (2*(A+c)*Real.log 4/c)
  refine ⟨Real.exp a, ?_, ?_⟩
  · rw [← Real.log_lt_log_iff (by norm_num : (0:ℝ) < 4) (Real.exp_pos a), Real.log_exp]
    exact lt_of_lt_of_le (by linarith : Real.log 4 < Real.log 4+1) (le_max_left _ _)
  · rw [Real.log_exp, mul_comm c]
    exact (div_le_iff₀ hc).mp (le_max_right _ _)

def FamilyGrowth (F : ι → Seq) (D : Set ℂ) :=
  ∀ z b, 0 < b → closedBall z b ⊆ D →
    ∃ A : ℝ, ∀ i, Rate (step (F i)) (closedBall z b) A

def FamilyReset (F : ι → Seq) (U : Set ℂ) (c : ℝ) :=
  ∀ z b, 0 < b → closedBall z b ⊆ U →
    ∀ i, Rate (step (F i)) (closedBall z b) (-c)

def FamilyReach (F : ι → Seq) (U D : Set ℂ) :=
  ∀ z ∈ U, ∀ b : ℝ, 0 < b → closedBall z b ⊆ D →
    (∃ c : ℝ, 0 < c ∧ ∀ i, Rate (step (F i)) (closedBall z b) (-c)) →
    ball z b ⊆ U

theorem reach_domain {F : ι → Seq} {c : ℝ} (hc : 0 < c)
    (hd : ∀ i n, DifferentiableOn ℂ (F i n) D)
    (ho : IsOpen D) (hD : IsPreconnected D) (hU : IsOpen U) (hs : (D ∩ U).Nonempty)
    (hg : FamilyGrowth F D) (hr : FamilyReset F U c) (he : FamilyReach F U D) :
    D ⊆ U := by
  apply hD.subset_of_closure_inter_subset hU hs
  rintro z ⟨hz,hzD⟩
  by_contra hn
  obtain ⟨b,hb,hbD⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hzD)
  obtain ⟨A,hA⟩ := hg z b hb hbD
  obtain ⟨M,hm,hlog⟩ := choose_factor (max A 0) hc
  have hm' : 0 < M := by linarith
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.mp hz (b/M) (by positivity)
  let d := infDist w Uᶜ
  have hcomp : (Uᶜ).Nonempty := ⟨z,hn⟩
  have hd0 : 0 < d := (hU.isClosed_compl.notMem_iff_infDist_pos hcomp).mp (by simpa using hw)
  have hd1 : d ≤ dist z w := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem (show z ∈ Uᶜ from hn)
  let a := d/2
  have ha : 0 < a := by unfold a; positivity
  have hsmall : closedBall w a ⊆ U :=
    (closedBall_subset_ball (show a < d by unfold a; linarith)).trans ball_infDist_compl_subset
  have hbig : closedBall w (M*a) ⊆ closedBall z b := by
    apply closedBall_subset_closedBall'
    rw [dist_comm]
    have h0 := (lt_div_iff₀ hm').mp hwz
    have h1 := mul_le_mul_of_nonneg_right hm.le (dist_nonneg (x:=z) (y:=w))
    have h2 := mul_le_mul_of_nonneg_left hd1 hm'.le
    unfold a
    nlinarith
  have hm4 : 4*a < M*a := mul_lt_mul_of_pos_right hm ha
  have hreach : ball w (4*a) ⊆ U := by
    apply he w hw _ (by positivity)
      ((closedBall_subset_closedBall hm4.le).trans (hbig.trans hbD))
    refine ⟨c/2, by positivity, fun i => ?_⟩
    rw [← neg_div]
    exact fixed_rate_push ha hm (le_max_right A 0) hc hlog
      (fun n => ((hd i (n+1)).sub (hd i n)).mono (hbig.trans hbD))
      (hr _ _ ha hsmall i)
      (((hA i).mono hbig).weaken (le_max_left _ _))
  obtain ⟨y,hy,hyd⟩ := hU.isClosed_compl.exists_infDist_eq_dist hcomp w
  apply hy
  apply hreach
  rw [mem_ball, dist_comm, ← hyd]
  change d < 4*a
  unfold a
  linarith

end QV.Period
