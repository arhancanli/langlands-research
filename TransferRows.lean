import TransferFourier
import TransferRound

/-! Uniform recovery from all sufficiently high moments of one parity.
Only one absolutely summable weighted row is needed. -/
noncomputable section
open Complex Filter Topology QV.Moment
namespace QV.Transfer

variable {L : ℝ} {d p n₀ : ℕ} {c : ℤ → ℂ}

def boundedRow (L : ℝ) (d : ℕ) (c : ℤ → ℂ) :=
  Summable fun k => ‖c k‖ * ‖beta (freq L k) d‖

def highZeros (L : ℝ) (p n₀ : ℕ) (c : ℤ → ℂ) :=
  ∀ n ≥ n₀, n%2=p%2 → ∑' k, c k * beta (freq L k) n = 0

theorem row_gamma_bound (hL : 0 < L) (d : ℕ) (k : ℤ) :
    ‖Gamma (freq L k + 1)‖ ≤ ‖beta (freq L k) d‖ := by
  have h := (rounded_limit hL.ne' k (hit_grow hL 0 0) (hit_log hL 0 0)).norm
  rw [norm_mul, spin_norm, one_mul] at h
  apply le_of_tendsto h
  filter_upwards [(hit_grow hL 0 0).eventually (eventually_ge_atTop d)] with n hn
  exact beta_le (freq_re L k) hn

theorem sum_gamma (hL : 0 < L) (hc : boundedRow L d c) :
    Summable fun k => ‖c k * Gamma (freq L k + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hc
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (row_gamma_bound hL d k) (norm_nonneg _)

theorem vanish_fourier (hL : 0 < L) (hc : boundedRow L d c)
    (hz : highZeros L p n₀ c) (x : ℝ) :
    ∑' k, c k * Gamma (freq L k + 1) * spin k x = 0 := by
  let F (n : ℕ) (k : ℤ) := c k * beta (freq L k) (hit L x p n)
  let g (k : ℤ) := c k * Gamma (freq L k + 1) * spin k x
  have hg (k : ℤ) : Tendsto (fun n => F n k) atTop (𝓝 (g k)) := by
    unfold g
    rw [mul_assoc, mul_comm (Gamma _)]
    exact (rounded_limit hL.ne' k (hit_grow hL x p) (hit_log hL x p)).const_mul _
  have hb : ∀ᶠ n in atTop, ∀ k, ‖F n k‖ ≤ ‖c k‖ * ‖beta (freq L k) d‖ := by
    filter_upwards [(hit_grow hL x p).eventually (eventually_ge_atTop d)] with n hn
    intro k
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (beta_le (freq_re L k) hn) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence (f:=F) (g:=g) hc hg hb
  have h0 : Tendsto (fun n => ∑' k, F n k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(hit_grow hL x p).eventually (eventually_ge_atTop n₀)] with n hn
    exact (hz _ hn (hit_parity _ _ _ _)).symm
  exact tendsto_nhds_unique ht h0

theorem high_unique (hL : 0 < L) (hc : boundedRow L d c)
    (hz : highZeros L p n₀ c) (k : ℤ) : c k = 0 := by
  have hh := spin_fourier (c:=fun r => c r * Gamma (freq L r + 1))
    (sum_gamma hL hc) (vanish_fourier hL hc hz) k
  have hp : 0 < (freq L k + 1).re := by simp [freq_re]
  exact (mul_eq_zero.mp hh).resolve_right (Gamma_ne_zero_of_re_pos hp)

end QV.Transfer
