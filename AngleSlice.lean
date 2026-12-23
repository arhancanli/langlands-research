import AngleAverage

noncomputable section
namespace QV.Angle

open Finset
variable {ι κ : Type*}

/-- A transitive normal subgroup gives exactly one fixed point on
average on each coset, counted with multiplicities. -/
theorem slice_card (s : Finset ι) (t : Finset κ) (hit : ι → κ → Prop)
    [∀ i j, Decidable (hit i j)] (m : ℕ)
    (h : ∀ j ∈ t, (s.filter (fun i => hit i j)).card=m)
    (ht : t.card*m=s.card) :
    ∑ i ∈ s, (t.filter (hit i)).card = s.card := by
  have h1 (i : ι) : (t.filter (hit i)).card = ∑ j ∈ t, if hit i j then 1 else 0 := by
    simp
  simp_rw [h1]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ t, m := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter]
      simpa using h j hj
    _ = _ := by simp [ht]

variable (s : Finset ι) (k : ι → ℕ)

theorem weights (hs : s.Nonempty) (hk : ∑ i ∈ s, k i=s.card) :
    ∑ i ∈ s, (k i : ℝ)/s.card = 1 := by
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hk]
  exact mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')

theorem positive_weight (hs : s.Nonempty) {i : ι} (h : 0 < k i) :
    0 < (k i : ℝ)/s.card := by
  have := hs.card_pos
  positivity

variable (w r : ι → ℝ)

theorem unit_lower (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, (if r i=1 then w i else 0) ≤ ∑ i ∈ s, w i*(r i)^2 := by
  refine sum_le_sum fun i hi => ?_
  split
  · next he => simp [he]
  · exact mul_nonneg (hw i hi) (sq_nonneg _)

theorem zero_forces (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∑ i ∈ s, w i*(r i)^2 ≤ 0)
    {i : ι} (hi : i ∈ s) (hp : 0 < w i) : r i = 0 := by
  have aux : ∀ j ∈ s, 0 ≤ w j*(r j)^2 :=
    fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)
  have h := (sum_eq_zero_iff_of_nonneg aux).mp (le_antisymm ht (sum_nonneg aux)) i hi
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hp.ne')

end QV.Angle
