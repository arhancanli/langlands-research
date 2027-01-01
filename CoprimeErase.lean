import CoprimeExact

noncomputable section
namespace QV.Coprime
open Finset

variable {L : Type*} [Fintype L] {n m : ℕ}

theorem min_at_rank (x : Fin n → ℚ) (y : Fin m → ℚ) (d : ℕ) (hd : d ≤ n*m) :
    ∃ s : Finset (Fin n × Fin m), s.card = d ∧
      ∀ t, t.card = d → cost x y s ≤ cost x y t := by
  let S := powersetCard d (univ : Finset (Fin n × Fin m))
  have ok (s) : s ∈ S ↔ s.card = d := by simp [S]
  obtain ⟨s,hs,low⟩ := exists_min_image S (cost x y)
    (powersetCard_nonempty.mpr (by simpa using hd))
  exact ⟨s,(ok s).mp hs,fun t ht => low t ((ok t).mpr ht)⟩

def ordinate (x : Fin n → ℚ) (y : Fin m → ℚ) (d : ℕ) (hd : d ≤ n*m) : ℚ :=
  cost x y (min_at_rank x y d hd).choose

theorem ordinate_bounds (x : Fin n → ℚ) (y : Fin m → ℚ) (d : ℕ) (hd : d ≤ n*m) :
    (∀ t, t.card = d → ordinate x y d hd ≤ cost x y t) ∧
      (∃ s, s.card = d ∧ cost x y s = ordinate x y d hd) :=
  ⟨(min_at_rank x y d hd).choose_spec.2,
    (min_at_rank x y d hd).choose,(min_at_rank x y d hd).choose_spec.1,rfl⟩

variable {x : Fin n → ℚ} {y : Fin m → ℚ}
    {h : L → Fin n → ℚ} {b : L → Fin m → ℚ}

/-- Full rule in terms of actual sums of the d smallest tensor entries,
with arbitrary ties in the factor and product lists. -/
theorem tensor_rule (hx : Monotone x) (hy : Monotone y)
    (vx : ∀ t, lower t → 0 ≤ defect x h t) (vy : ∀ t, lower t → 0 ≤ defect y b t)
    (d : ℕ) (hd : d ≤ n*m) :
    (Fintype.card L : ℚ) * ordinate x y d hd = ∑ l, ordinate (h l) (b l) d hd ↔
      ∃ s, s.card = d ∧ lower s ∧
        aligned x y h b (fun l => ordinate (h l) (b l) d hd) s :=
  contact_iff hx hy vx vy d hd _ (fun l => (ordinate_bounds (h l) (b l) d hd).1)
    (ordinate_bounds x y d hd).1 (ordinate_bounds x y d hd).2

/-- A strict width advantage at a single label suffices.
The second factor can have nonconstant Newton slopes. -/
theorem erase_all (hx : Monotone x) (hy : Monotone y)
    (vx : ∀ t, lower t → 0 ≤ defect x h t) (vy : ∀ t, lower t → 0 ≤ defect y b t)
    (simple : ∀ t, lower t → (defect y b t = 0 ↔ t = ∅ ∨ t = univ))
    (l : L) (j j' : Fin m) (wide : ∀ i i', h l i' - h l i < b l j - b l j')
    (d : ℕ) (pos : 0 < d) (lt : d < n*m) :
    ∑ a, ordinate (h a) (b a) d lt.le < (Fintype.card L : ℚ) * ordinate x y d lt.le := by
  have minima := fun a => (ordinate_bounds (h a) (b a) d lt.le).1
  obtain ⟨s,cs,hs,opt⟩ := grid_minimum x y hx hy d lt.le
  obtain ⟨low,⟨t,ct,et⟩⟩ := ordinate_bounds x y d lt.le
  have eq : cost x y s = ordinate x y d lt.le :=
    le_antisymm ((opt t ct).trans_eq et) (low s cs)
  have weak := (bound_and_equality vx vy hs (fun a => minima a s cs)).1
  rw [eq] at weak
  apply lt_of_le_of_ne weak
  intro he
  obtain ⟨u,cu,_,_,bound⟩ :=
    (width_iff hx hy vx vy simple j d lt.le _ minima
      (fun a => (ordinate_bounds (h a) (b a) d lt.le).2) low ⟨t,ct,et⟩).mp he.symm
  have ne : 0 < u.card := by
    by_contra! hzero
    rw [show u.card = 0 by omega,zero_mul] at cu
    omega
  obtain ⟨i,hi⟩ := card_pos.mp ne
  have small : u.card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    by_contra! hle
    exact lt.not_ge ((Nat.mul_le_mul_right m hle).trans_eq cu)
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card small
  exact (wide i k).not_ge (bound l i hi k hk j j')

end QV.Coprime
