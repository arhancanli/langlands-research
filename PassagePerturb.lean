import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace QV.Passage

/-! After eliminating the blocks below the top we may perturb by
a single integral scalar times a diagonal power map. -/
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem diagonal_perturbation {p : ℕ} (P : (ι → ℂ) → ι → ℂ)
    (C : ℝ) (b : ∀ v i, ‖P v i‖ ≤ C * ‖v‖^p)
    (r : ℕ) (hr : C < (r : ℝ)) (v : ι → ℂ)
    (h : ∀ i, P v i = (r:ℂ) * v i ^ p) : v = 0 := by
  obtain ⟨i, hi, mx⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖v j‖) Finset.univ_nonempty
  have e : ‖v‖ = ‖v i‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).mpr
        (fun j => mx j (Finset.mem_univ j))
    · exact norm_le_pi_norm v i
  have d := b v i
  rw [h i, norm_mul, norm_pow, Complex.norm_natCast, ← e] at d
  by_contra hv
  exact (not_lt.mpr d) (mul_lt_mul_of_pos_right hr (pow_pos (norm_pos_iff.mpr hv) p))

theorem uniform_perturbation {p : ℕ} (P : (ι → ℂ) → ι → ℂ)
    (C : ℝ) (b : ∀ v i, ‖P v i‖ ≤ C * ‖v‖^p) :
    ∃ r : ℕ, ∀ v : ι → ℂ, (∀ i, P v i = (r:ℂ) * v i ^ p) → v = 0 := by
  obtain ⟨r,hr⟩ := exists_nat_gt C
  exact ⟨r,fun v => diagonal_perturbation P C b r hr v⟩

omit [Fintype ι] [Nonempty ι] in
theorem diagonal_injective {K : Type*} [Field K] (p : ℕ)
    (v : ι → K) (e : ∀ i, v i ^ p = 0) : v = 0 := by
  funext i
  exact eq_zero_of_pow_eq_zero (e i)

end QV.Passage
