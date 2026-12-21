import NormGram

/-! Bounds for a family in which the archimedean representative is
allowed to be chosen separately, after the exceptional set is known. -/
noncomputable section
open Finset
namespace QV.NormSieve
variable {ι κ α : Type*} {s : Finset ι} {t : Finset κ} {A : κ → ι → ℂ}
variable {Y E D : ℝ}

theorem row_bound (hy : 0 ≤ Y) (he : 0 ≤ E)
    (hi : ∀ j ∈ t, ‖gram s A j j‖ ≤ Y)
    (ho : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → ‖gram s A j k‖ ≤ E)
    (c : ι → ℂ) :
    energy t (eval s A c) ≤ (Y + t.card*E)*energy s c := by
  classical
  apply large_sieve (by positivity)
  intro j hj
  calc
    _ ≤ ∑ k ∈ t, ((if j = k then Y else 0) + E) := by
      apply sum_le_sum
      intro k hk
      by_cases h : j = k
      · subst k; simpa using (le_add_of_le_of_nonneg (hi j hj) he)
      · simpa [h] using ho j hj k hk h
    _ = _ := by simp [sum_add_distrib, hj]

theorem count_single {f : κ → ℂ} (hd : ∀ j ∈ t, D ≤ ‖f j‖^2) (hu : energy t f ≤ Y) :
    (t.card:ℝ)*D ≤ Y := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hd).trans hu

theorem count_joint {f g : κ → ℂ}
    (hd : ∀ j ∈ t, D ≤ ‖f j‖*‖g j‖) (hd' : 0 ≤ D)
    (hu : energy t f ≤ Y) (hv : energy t g ≤ E) :
    ((t.card:ℝ)*D)^2 ≤ Y*E := by
  have hh : (t.card:ℝ)*D ≤ ∑ j ∈ t, ‖f j‖*‖g j‖ := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hd
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  apply (sum_mul_sq_le_sq_mul_sq t (fun j => ‖f j‖) (fun j => ‖g j‖)).trans
  exact mul_le_mul hu hv (energy_nonneg t g) ((energy_nonneg t f).trans hu)

theorem select_bad (t : Finset κ) (b : κ → α → ℂ) [Nonempty α]
    (h : ∀ choice : κ → α, energy t (fun j => b j (choice j)) ≤ Y)
    (hc : ∀ j ∈ t, ∃ a, D ≤ ‖b j a‖^2) : (t.card:ℝ)*D ≤ Y := by
  classical
  have ha : ∀ j, ∃ a, j ∈ t → D ≤ ‖b j a‖^2 := by
    intro j
    by_cases hj : j ∈ t
    · obtain ⟨a,hb⟩ := hc j hj
      exact ⟨a,fun _ => hb⟩
    exact ⟨Classical.arbitrary α,fun he => (hj he).elim⟩
  choose choice ht using ha
  exact count_single ht (h choice)

end QV.NormSieve
