import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform control of all differentiated Fourier series at the boundary. -/
noncomputable section
open Real
namespace QV.Vertical

def jet (d : ℝ) (r : ℕ) : ℝ :=
  ((2*(r+2)).factorial : ℝ) / d^(2*(r+2))

lemma jet_majorant {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (r : ℕ) :
    x^r * exp (-(d * √x)) ≤ jet d r * (1/x^2) := by
  have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ d*√x by positivity) (2*(r+2))
  rw [mul_pow, pow_mul (√x), Real.sq_sqrt hx.le, pow_add] at h
  have hf : (0 : ℝ) < ((2*(r+2)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hf] at h
  unfold jet
  rw [exp_neg]
  field_simp
  convert h using 1
  ring

def zetaTwo : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^2

theorem tail_two : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa using h

theorem uniform_jet {d K : ℝ} {A : ℕ → ℝ} (hd : 0 < d) (hk : 0 ≤ K) (r : ℕ)
    (ha : ∀ n, 0 ≤ A n)
    (hb : ∀ n : ℕ, A n ≤ K * exp (-(d * √((n:ℝ)+1)))) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^r * A n) ∧
    (∑' n : ℕ, ((n:ℝ)+1)^r * A n) ≤ K * jet d r * zetaTwo := by
  have hu := tail_two.mul_left (K*jet d r)
  have hl (n : ℕ) : 0 ≤ ((n:ℝ)+1)^r * A n := mul_nonneg (by positivity) (ha n)
  have hf (n : ℕ) : ((n:ℝ)+1)^r * A n ≤ K*jet d r*(1/((n:ℝ)+1)^2) := by
    refine (mul_le_mul_of_nonneg_left (hb n) (by positivity : 0 ≤ ((n:ℝ)+1)^r)).trans ?_
    rw [mul_left_comm, mul_assoc K (jet d r)]
    exact mul_le_mul_of_nonneg_left (jet_majorant hd (by positivity) r) hk
  have hs := Summable.of_nonneg_of_le hl hf hu
  refine ⟨hs, (hs.tsum_le_tsum hf hu).trans_eq ?_⟩
  rw [tsum_mul_left]
  rfl

end QV.Vertical
