import CoprimeMinimum

noncomputable section
namespace QV.Coprime
open Finset

variable {I J L : Type*} [PartialOrder I] [PartialOrder J]

theorem lower_col [Fintype I] [DecidableEq I] [DecidableEq J]
    {s : Finset (I × J)} (hs : lower s) (j : J) : lower (col s j) := by
  intro i hi i' le
  exact mem_filter.mpr ⟨mem_univ _,hs (i,j) (mem_filter.mp hi).2 (i',j) ⟨le, le_rfl⟩⟩

theorem lower_row [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : Finset (I × J)} (hs : lower s) (i : I) : lower (row s i) := by
  intro j hj j' le
  exact mem_filter.mpr ⟨mem_univ _,hs (i,j) (mem_filter.mp hj).2 (i,j') ⟨le_rfl,le⟩⟩

variable [Fintype L]

theorem zeros (u : L → ℚ) (hu : ∀ l, 0 ≤ u l) :
    0 ≤ ∑ l, u l ∧ ((∑ l, u l) = 0 ↔ ∀ l, u l = 0) := by
  have h (l) (_ : l ∈ (univ : Finset L)) := hu l
  exact ⟨sum_nonneg h,by simpa using (sum_eq_zero_iff_of_nonneg h)⟩

variable {n m : ℕ} {x : Fin n → ℚ} {y : Fin m → ℚ}
    {h : L → Fin n → ℚ} {b : L → Fin m → ℚ} {H : L → ℚ}

def aligned (x : Fin n → ℚ) (y : Fin m → ℚ)
    (h : L → Fin n → ℚ) (b : L → Fin m → ℚ) (H : L → ℚ)
    (s : Finset (Fin n × Fin m)) : Prop :=
  (∀ j, defect x h (col s j) = 0) ∧ (∀ i, defect y b (row s i) = 0) ∧
  ∀ l, cost (h l) (b l) s = H l

theorem bound_and_equality
    (vx : ∀ t, lower t → 0 ≤ defect x h t)
    (vy : ∀ t, lower t → 0 ≤ defect y b t)
    {s : Finset (Fin n × Fin m)} (hs : lower s)
    (minima : ∀ l, H l ≤ cost (h l) (b l) s) :
    (∑ l, H l) ≤ (Fintype.card L : ℚ) * cost x y s ∧
    ((Fintype.card L : ℚ) * cost x y s = ∑ l, H l ↔ aligned x y h b H s) := by
  obtain ⟨u,ue⟩ := zeros (fun j => defect x h (col s j))
    (fun j => vx _ (lower_col hs j))
  obtain ⟨v,ve⟩ := zeros (fun i => defect y b (row s i))
    (fun i => vy _ (lower_row hs i))
  obtain ⟨w,we⟩ := zeros (fun l => cost (h l) (b l) s - H l)
    (fun l => sub_nonneg.mpr (minima l))
  have E := decompose x y h b s H
  refine ⟨by linarith, ?_⟩
  unfold aligned
  simp only [sub_eq_zero] at we
  rw [← ue, ← ve, ← we]
  constructor
  · intro eq
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a,b,c⟩
    linarith

/-- Exact contact criterion. The witness on the right need not be
assumed Newton-minimizing. H contains the separate label minima. -/
theorem contact_iff (hx : Monotone x) (hy : Monotone y)
    (vx : ∀ t, lower t → 0 ≤ defect x h t)
    (vy : ∀ t, lower t → 0 ≤ defect y b t)
    (d : ℕ) (hd : d ≤ n*m) (N : ℚ)
    (minima : ∀ l t, t.card = d → H l ≤ cost (h l) (b l) t)
    (least : ∀ t, t.card = d → N ≤ cost x y t)
    (attain : ∃ s, s.card = d ∧ cost x y s = N) :
    (Fintype.card L : ℚ) * N = ∑ l, H l ↔
      ∃ s, s.card = d ∧ lower s ∧ aligned x y h b H s := by
  obtain ⟨s,card,hs,opt⟩ := grid_minimum x y hx hy d hd
  obtain ⟨t,ct,ht⟩ := attain
  have eq := le_antisymm (opt t ct) (by rw [ht]; exact least s card)
  rw [ht] at eq
  obtain ⟨bound,iff⟩ := bound_and_equality vx vy hs (fun l => minima l s card)
  rw [eq] at bound iff
  constructor
  · exact fun hN => ⟨s,card,hs,iff.mp hN⟩
  · rintro ⟨a,ca,low,align⟩
    have he := (bound_and_equality vx vy low (fun l => minima l a ca)).2.mpr align
    exact le_antisymm ((mul_le_mul_of_nonneg_left (least a ca)
      (Nat.cast_nonneg _)).trans_eq he) bound

end QV.Coprime
