import CoprimeBoundary

namespace QV.Coprime
open Finset

variable {L : Type*} [Fintype L] {n m : ℕ}
    {x : Fin n → ℚ} {y : Fin m → ℚ}
    {h : L → Fin n → ℚ} {b : L → Fin m → ℚ} {H : L → ℚ}

omit [Fintype L] in
theorem rectangle_minimum (u : Finset (Fin n)) {d : ℕ} (hd : u.card * m = d)
    (l : L) (minima : ∀ t, t.card = d → H l ≤ cost (h l) (b l) t)
    (attain : ∃ t, t.card = d ∧ cost (h l) (b l) t = H l) :
    cost (h l) (b l) (u ×ˢ univ) = H l ↔
      ∀ i ∈ u, ∀ i' ∉ u, ∀ j j', b l j - b l j' ≤ h l i' - h l i := by
  rw [← rectangle_test]
  have card : (u ×ˢ (univ : Finset (Fin m))).card = d := by simpa using hd
  rw [card]
  constructor
  · intro eq t ht
    rw [eq]
    exact minima t ht
  · intro low
    obtain ⟨t,ct,eq⟩ := attain
    exact le_antisymm ((low t ct).trans_eq eq) (minima _ card)

/-- An exact width rule for the second factor with no interior contacts.
Every jump inside a first-factor prefix is compared to every jump outside,
so equalities at the boundary are deliberately allowed. -/
theorem width_iff (hx : Monotone x) (hy : Monotone y)
    (vx : ∀ t, lower t → 0 ≤ defect x h t)
    (vy : ∀ t, lower t → 0 ≤ defect y b t)
    (simple : ∀ t, lower t → (defect y b t = 0 ↔ t = ∅ ∨ t = univ))
    (j₀ : Fin m) (d : ℕ) (hd : d ≤ n*m) (N : ℚ)
    (minima : ∀ l t, t.card = d → H l ≤ cost (h l) (b l) t)
    (ha : ∀ l, ∃ t, t.card = d ∧ cost (h l) (b l) t = H l)
    (least : ∀ t, t.card = d → N ≤ cost x y t)
    (attain : ∃ s, s.card = d ∧ cost x y s = N) :
    (Fintype.card L : ℚ) * N = ∑ l, H l ↔
      ∃ u : Finset (Fin n), u.card * m = d ∧ lower u ∧ defect x h u = 0 ∧
        ∀ l, ∀ i ∈ u, ∀ i' ∉ u, ∀ j j', b l j - b l j' ≤ h l i' - h l i := by
  rw [contact_iff hx hy vx vy d hd N minima least attain]
  constructor
  · rintro ⟨s,cs,lo,a,c,e⟩
    have rect := rectangle j₀ (fun i => (simple _ (lower_row lo i)).mp (c i))
    have card : (col s j₀).card * m = d := by
      have q := congrArg Finset.card rect
      rw [cs, card_product,card_univ,Fintype.card_fin] at q
      exact q.symm
    refine ⟨col s j₀,card,lower_col lo _,a _,fun l =>
      (rectangle_minimum _ card l (minima l) (ha l)).mp ?_⟩
    rw [← rect]
    exact e l
  · rintro ⟨u,cu,lu,du,eq⟩
    let s := u ×ˢ (univ : Finset (Fin m))
    have low : lower s := by
      rintro ⟨i,j⟩ hij ⟨a,c⟩ le
      exact mem_product.mpr ⟨lu _ (mem_product.mp hij).1 a le.1,mem_univ _⟩
    refine ⟨s,by simpa [s] using cu,low,?_,?_,?_⟩
    · intro j
      have col_eq : col s j = u := by ext; simp [s,col]
      rwa [col_eq]
    · intro i
      apply (simple _ (lower_row low i)).mpr
      by_cases hi : i ∈ u
      · exact Or.inr (by ext; simp [s,row,hi])
      · exact Or.inl (by ext; simp [s,row,hi])
    · exact fun l => (rectangle_minimum u cu l (minima l) (ha l)).mpr (eq l)

end QV.Coprime
