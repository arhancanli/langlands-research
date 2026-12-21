import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Subsequences of either parity hit every logarithmic phase. -/
noncomputable section
open Filter Topology
namespace QV.Transfer

def hit (L x : ℝ) (p n : ℕ) : ℕ := 2*⌊Real.exp (L*(x+n))/2⌋₊+p

theorem hit_parity (L x : ℝ) (p n : ℕ) : hit L x p n % 2 = p % 2 := by
  unfold hit
  omega

theorem hit_error (L x : ℝ) (p n : ℕ) :
    |(hit L x p n:ℝ)-Real.exp (L*(x+n))| ≤ p+2 := by
  have ha := Nat.floor_le (by positivity : (0:ℝ) ≤ Real.exp (L*(x+n))/2)
  have hb := Nat.lt_floor_add_one (Real.exp (L*(x+n))/2)
  unfold hit
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem grow {L : ℝ} (hL : 0 < L) (x : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (L*(x+n))) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop).const_mul_atTop hL)

theorem hit_grow {L : ℝ} (hL : 0 < L) (x : ℝ) (p : ℕ) :
    Tendsto (hit L x p) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(grow hL x).eventually (eventually_ge_atTop ((b:ℝ)+p+2))] with n hn
  have he := (abs_le.mp (hit_error L x p n)).1
  exact_mod_cast (by linarith : (b:ℝ) ≤ (hit L x p n:ℝ))

theorem hit_ratio {L : ℝ} (hL : 0 < L) (x : ℝ) (p : ℕ) :
    Tendsto (fun n => (hit L x p n:ℝ)/Real.exp (L*(x+n))) atTop (𝓝 1) := by
  have ht := (grow hL x).inv_tendsto_atTop.const_mul ((p:ℝ)+2)
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs, div_sub_one (Real.exp_pos _).ne', abs_div, abs_of_pos (Real.exp_pos _),
      Pi.inv_apply, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hit_error L x p n) (Real.exp_pos _).le

theorem hit_log {L : ℝ} (hL : 0 < L) (x : ℝ) (p : ℕ) :
    Tendsto (fun n => Real.log (hit L x p n)/L-n) atTop (𝓝 x) := by
  have ht := ((hit_ratio hL x p).log (by norm_num : (1:ℝ) ≠ 0)).div_const L
  have hh := ht.add_const x
  rw [Real.log_one, zero_div, zero_add] at hh
  apply hh.congr'
  filter_upwards [(hit_grow hL x p).eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.log_div (Nat.cast_ne_zero.mpr hn.ne') (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

end QV.Transfer
