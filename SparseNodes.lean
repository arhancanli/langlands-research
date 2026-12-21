import GridLine

/-! Missing grid points: separate the selected sample intervals, then invert
the moving evaluation matrix uniformly for all independent choices of points. -/
noncomputable section
open Matrix Set QV.Angular QV.Grid
namespace QV.Sparse

variable {n : ℕ}
def pos (u : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ := (2*(i.val+1)+u i)/3

theorem pos_mem {u : Fin (n+1) → ℝ} (hu : u ∈ Icc 0 1) (i : Fin (n+1)) :
    pos u i ∈ Icc 0 (width n) := by
  have hl : 0 ≤ u i := hu.1 i
  have hh : u i ≤ 1 := hu.2 i
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold pos width
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem pos_mono {u : Fin (n+1) → ℝ} (hu : u ∈ Icc 0 1) : StrictMono (pos u) := by
  intro i j hij
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
  have hi : u i ≤ 1 := hu.2 i
  have hj : 0 ≤ u j := hu.1 j
  unfold pos
  linarith

def sampleMatrix (u : Fin (n+1) → ℝ) :=
  vandermonde (fun j : Fin (n+1) => (pos u j : ℂ))

theorem sample_unit {u : Fin (n+1) → ℝ} (hu : u ∈ Icc 0 1) :
    IsUnit (sampleMatrix u).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
    (Complex.ofReal_injective.comp (pos_mono hu).injective))

theorem continuous_sample : Continuous (sampleMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  simp only [sampleMatrix, vandermonde_apply, pos]
  fun_prop

theorem continuous_sample_inv :
    ContinuousOn (fun u : Fin (n+1) → ℝ => (sampleMatrix u)⁻¹) (Icc 0 1) := by
  intro x hx
  have hi : ContinuousAt Ring.inverse (sampleMatrix x).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (sample_unit hx).ne_zero
  exact ((continuousAt_matrix_inv _ hi).comp continuous_sample.continuousAt).continuousWithinAt

theorem separated_recover (k : Fin (n+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin (n+1) → ℝ, u ∈ Icc 0 1 → ∀ p : Fin (n+1) → ℂ,
      ∀ B : ℝ, 0 ≤ B → (∀ j, ‖evalAt (pos u j) p‖ ≤ B) → ‖p k‖ ≤ C * B := by
  have hc : ContinuousOn (fun u : Fin (n+1) → ℝ =>
      ∑ j, ‖(sampleMatrix u)⁻¹ k j‖) (Icc 0 1) :=
    continuousOn_finsetSum _ fun j _ => by
      have he : Continuous (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => A k j) :=
        continuous_id.matrix_elem k j
      exact (he.comp_continuousOn continuous_sample_inv).norm
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u hu p B hB he
  have hsum : (∑ j, ‖(sampleMatrix u)⁻¹ k j‖) ≤ max C 0 :=
    le_trans (Real.le_norm_self _) ((hC u hu).trans (le_max_left _ _))
  have hinv : (sampleMatrix u)⁻¹ *ᵥ sampleMatrix u *ᵥ p = p := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (sample_unit hu), one_mulVec]
  calc
    ‖p k‖ = ‖((sampleMatrix u)⁻¹ *ᵥ sampleMatrix u *ᵥ p) k‖ := by rw [hinv]
    _ ≤ ∑ j, ‖(sampleMatrix u)⁻¹ k j‖ * B := by
      change ‖∑ j, (sampleMatrix u)⁻¹ k j * (sampleMatrix u *ᵥ p) j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      have heq : (sampleMatrix u *ᵥ p) j = evalAt (pos u j) p := by
        simp [sampleMatrix, Matrix.mulVec, dotProduct, vandermonde_apply, evalAt]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum hB

theorem missing_point (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin (n+1) → ℝ, u ∈ Icc 0 1 →
       ∀ (f : ℝ → ℂ) (B R : ℝ), 0 ≤ B → 0 ≤ R →
       LineSmooth n f R → (∀ j, ‖f (pos u j)‖ ≤ B) → ‖f 0‖ ≤ C * (B+R) := by
  obtain ⟨C,hC,h⟩ := separated_recover (0 : Fin (n+1))
  have hr := rem_nonneg n
  refine ⟨C * (1 + remConst n), by positivity, ?_⟩
  intro u hu f B R hB hR hf hb
  have hd : ∀ j, ‖evalAt (pos u j) (tcoeff n (width n) f)‖ ≤ B + remConst n * R := by
    intro j
    rw [add_comm B]
    refine (norm_le_norm_sub_add _ (f (pos u j))).trans (add_le_add ?_ (hb j))
    rw [norm_sub_rev]
    exact line_remainder hf (pos_mem hu j)
  have he := h u hu (tcoeff n (width n) f) _ (by positivity) hd
  simp only [tcoeff, Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDerivWithin_zero] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (noise hB hR) hC)

end QV.Sparse
