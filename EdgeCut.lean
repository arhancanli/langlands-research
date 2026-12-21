import EdgeDisc
import TransferBeta

/-! Scale choices for the local projection near a tangent circle. -/
noncomputable section
open Finset Complex QV.Transfer
namespace QV.Edge

theorem beta_large (s : ℂ) (h : 0 < |s.im|) (m : ℕ) :
    ‖beta s m‖ ≤ (m / |s.im| : ℝ)^m := by
  rw [beta_eq, norm_prod]
  apply le_trans (b := ∏ _j ∈ range m, (m / |s.im| : ℝ))
  · apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j hj
    have hb : |s.im| ≤ ‖s+1+j‖ := by
      simpa using Complex.abs_im_le_norm (s+1+j)
    have hc : ‖(j:ℂ)+1‖ ≤ m := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_natCast, norm_one]
      exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    rw [norm_div]
    exact div_le_div₀ (by positivity) hc h hb
  · simp [div_pow]

variable {R N B c κ A : ℝ}

theorem gap (hr : 0 < R) (hn : 1 < N) :
    R / (2*N^2) ≤ R-near R N := by
  have hn1 : 1 ≤ N^2 := by nlinarith
  have hn2 : 0 < N^2 := by linarith
  have h : Real.exp (-(1/N^2)) ≤ (1/N^2+1)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (Real.add_one_le_exp _)
  have h1 : 1/(2*N^2) ≤ 1-(1/N^2+1)⁻¹ := by
    field_simp
    nlinarith
  rw [div_eq_mul_one_div R]
  unfold near
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (le_sub_comm.mp h1)) hr.le]

def scale (κ N : ℝ) := Real.exp (-κ*N/Real.log N)

theorem scale_bound (hn : 2 ≤ N) :
    Real.log (2*N^2/scale κ N) ≤ 3*Real.log N + κ*N/Real.log N := by
  have h0 : 0 < N := by linarith
  unfold scale
  rw [Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
  push_cast
  rw [neg_mul, neg_div]
  linarith [Real.log_le_log (by norm_num) hn]

/-- The small parameter κ can be taken after the exponent B is fixed. -/
theorem central_room (hn : 2 ≤ N) (hB : 0 ≤ B)
    (hs : 9*B*Real.log N^2 ≤ c*N) (hk : 3*B*κ ≤ c) :
    B * (3*Real.log N) * Real.log (2*N^2/scale κ N) ≤ 2*c*N := by
  have hn' : 1 < N := by linarith
  have h := scale_bound (κ := κ) hn
  have hp := Real.log_pos hn'
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ B * (3*Real.log N) by positivity)).trans ?_
  rw [mul_add]
  have he : B*(3*Real.log N)*(κ*N/Real.log N) = 3*B*κ*N := by
    field_simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ N by linarith)]

/-- After the cutoff |k| >= N^3, two thirds of the exponent of
the beta estimate remain, absorbing a growing polynomial weight. -/
theorem tail_room {L M U : ℝ}
    (hu : 0 ≤ U) (hm : 0 ≤ M) (hh : 3*L ≤ U)
    (hp : 3*B ≤ M) (hg : 3*A ≤ M*U) :
    M*(L-U)+B*U ≤ -A := by
  nlinarith [mul_le_mul_of_nonneg_left hh hm,
    mul_le_mul_of_nonneg_right hp hu]

end QV.Edge
