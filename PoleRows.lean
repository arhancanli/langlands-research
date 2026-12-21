import PoleDecay

/-! One parity of zero beta moments forces an absolutely summable row
of logarithmic Fourier coefficients to vanish. This uses the quantitative
binomial projection instead of density of polynomials. -/
noncomputable section
open QV.Moment Complex Finset MeasureTheory Set
open scoped Interval
namespace QV.Pole

variable {L b ρ : ℝ} {ε : ℂ} {c : ℤ → ℂ}

def RowVanish (L : ℝ) (ε : ℂ) (c : ℤ → ℂ) :=
  ∀ j : ℕ, HasSum (fun k => (1+ε*(-1)^j)*(c k*moment (freq L k) j)) 0

def sampleWeight (L b : ℝ) (n j : ℕ) (r : ℤ) :=
  ∫ x in (0:ℝ)..1, (param L b x:ℂ)^freq L r * weight (param L b x) 1 n j

theorem split_test (L b : ℝ) (ε : ℂ) (n : ℕ) (r k : ℤ) :
    test L b ε n r k = ∑ j ∈ range (n+1),
      sampleWeight L b n j r * ((1+ε*(-1)^j) * moment (freq L k) j) := by
  have hw (j : ℕ) : Continuous (fun x : ℝ => weight (param L b x) 1 n j) := by
    unfold weight param
    fun_prop
  simp only [sampleWeight, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum (f:= fun j x =>
     (param L b x:ℂ)^freq L r * weight (param L b x) 1 n j *
       ((1+ε*(-1)^j) * moment (freq L k) j))
    (fun j _ => (((phase_cont L b _).mul (hw j)).mul continuous_const).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [weighted, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem test_zero (h : RowVanish L ε c) (b : ℝ) (n : ℕ) (r : ℤ) :
    HasSum (fun k : ℤ => c k * test L b ε n r k) 0 := by
  have hg := hasSum_sum (s:=range (n+1))
    (f:=fun j k => sampleWeight L b n j r * ((1+ε*(-1)^j)*(c k*moment (freq L k) j)))
    (a:=fun j => sampleWeight L b n j r * 0)
    (fun j _ => (h j).mul_left _)
  simp only [mul_zero, sum_const_zero] at hg
  refine hg.congr_fun fun k => ?_
  rw [split_test, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem one_entry (hL : L ≠ 0) (he : ‖ε‖ = 1) (hs : Summable fun k => ‖c k‖)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, param L b x ≤ 1 ∧ 1-param L b x ≤ ρ ∧ 2*param L b x-1 ≤ ρ)
    (h : RowVanish L ε c) (n : ℕ) (r : ℤ) :
    ‖c r * moment (freq L r) n‖ ≤ ((∑' k, ‖c k‖)*2)*ρ^n := by
  have ha := (hasSum_ite_eq r (c r * moment (freq L r) n)).sub (test_zero h b n r)
  rw [sub_zero] at ha
  rw [mul_assoc]
  apply ha.norm_le_of_bounded (hs.hasSum.mul_right _)
  intro k
  have h1 := (project hL hp he n r k)
  rw [norm_sub_rev] at h1
  rw [show (if k = r then c r * moment (freq L r) n else 0) =
        c k * (if k = r then moment (freq L k) n else 0) by
        split <;> simp_all, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem log_window (hL : 0 < L) :
    ∃ b ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, param L b x ≤ 1 ∧ 1-param L b x ≤ ρ ∧ 2*param L b x-1 ≤ ρ := by
  let b := -L - 1
  let ρ := max (1-Real.exp b) (2*Real.exp (-1)-1)
  have h0 : Real.exp b < 1 := Real.exp_lt_one_iff.mpr (by unfold b; linarith)
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨b,ρ, le_trans (by linarith : 0 ≤ 1-Real.exp b) (le_max_left _ _),
    max_lt (by linarith [Real.exp_pos b]) (by linarith),?_⟩
  intro x hx
  have hlo : Real.exp b ≤ param L b x :=
    Real.exp_le_exp.mpr (by nlinarith [hx.1])
  have hhi : param L b x ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by unfold b; nlinarith [hx.2])
  exact ⟨hhi.trans h1.le, le_trans (by linarith) (le_max_left _ _),
    le_trans (by linarith) (le_max_right _ _)⟩

theorem row_unique (hL : 0 < L) (he : ‖ε‖ = 1)
    (hs : Summable fun k => ‖c k‖) (h : RowVanish L ε c) :
    ∀ r, c r = 0 := by
  obtain ⟨b,ρ,hρ,hu,hp⟩ := log_window hL
  exact fun r => beta_rigid (freq_re L r) hρ hu
    (fun n => one_entry hL.ne' he hs hp h n r)

end QV.Pole
