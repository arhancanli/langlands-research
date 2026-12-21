import TransferBeta

/-! Extract entries of the absolutely convergent Fourier series after
the beta limit. -/
noncomputable section
open Complex Finset Filter Topology QV.Moment MeasureTheory Set
namespace QV.Transfer

theorem spin_diff (r k : ℤ) (x : ℝ) :
    spin (k-r) x = spin k x * spin (-r) x := by
  unfold spin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem spin_integral (k : ℤ) :
    ∫ x in Ioc (0:ℝ) 1, spin k x = if k=0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact spin_mean k

theorem spin_fourier {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖)
    (hz : ∀ x : ℝ, ∑' k, c k * spin k x = 0) (r : ℤ) : c r = 0 := by
  let f (k : ℤ) (x : ℝ) := c k * spin (k-r) x
  have hf : ∀ k, Integrable (f k) (volume.restrict (Ioc 0 1)) := by
    intro k
    have hi : Continuous (f k) := by unfold f spin; fun_prop
    exact hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : ∀ k, ∫ x in Ioc (0:ℝ) 1, ‖f k x‖ = ‖c k‖ := by
    intro k
    simp [f,spin_norm]
  have hs : Summable (fun k => ∫ x in Ioc (0:ℝ) 1, ‖f k x‖) := by
    simpa only [hn] using hc
  have he : ∀ k, ∫ x in Ioc (0:ℝ) 1, f k x = if k=r then c r else 0 := by
    intro k
    rw [show f k = fun x => c k * spin (k-r) x from rfl, integral_const_mul, spin_integral]
    by_cases h : k=r <;> simp [h,sub_eq_zero]
  have hzero : ∀ x, ∑' k, f k x = 0 := by
    intro x
    simp only [f, spin_diff, ← mul_assoc, tsum_mul_right, hz, zero_mul]
  have h := integral_tsum_of_summable_integral_norm hf hs
  simp only [hzero, integral_zero, he, (hasSum_ite_eq r (c r)).tsum_eq] at h
  exact h
end QV.Transfer
