import CofiniteMoves

noncomputable section
namespace QV.Cofinite

/-! Irreducibility of the external tensor of the two standard
actions, with arbitrary nontrivial finite index sets. -/

open Matrix
variable {I J K : Type*} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [Field K] {S : Submodule K (Matrix I J K)}

theorem move_row (stab : Stable S) {i : I} {j : J}
    (one : single i j 1 ∈ S) (k : I) : single k j 1 ∈ S := by
  by_cases e : k=i
  · exact e ▸ one
  have h := row_closed stab one e
  rw [row_at,Matrix.single_mul_single_same,one_mul] at h
  exact h

theorem move_col (stab : Stable S) {i : I} {j : J}
    (one : single i j 1 ∈ S) (l : J) : single i l 1 ∈ S := by
  by_cases e : l=j
  · exact e ▸ one
  have h := col_closed stab one e
  rw [col_at,Matrix.single_mul_single_same,one_mul] at h
  exact h

theorem all_singles (stab : Stable S) {i : I} {j : J}
    (one : single i j 1 ∈ S) (x : I) (y : J) (a : K) : single x y a ∈ S := by
  have b := move_col stab (move_row stab one x) y
  simpa [smul_single] using S.smul_mem a b

theorem product_irred [Nontrivial I] [Nontrivial J] (stab : Stable S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases z : S = ⊥
  · exact Or.inl z
  right
  obtain ⟨B,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have nz : ∃ i j, B i j ≠ 0 := by
    by_contra! h
    exact ne (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,a⟩ := nz
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨l,hl⟩ := exists_ne j
  have one := isolate_single stab m a hk hl
  rw [eq_top_iff]
  intro C _
  rw [Matrix.matrix_eq_sum_single C]
  exact S.sum_mem fun x _ => S.sum_mem fun y _ => all_singles stab one x y (C x y)

theorem two_planes {U : Submodule K (Matrix (Fin 2) (Fin 2) K)}
    (stab : Stable U) : U = ⊥ ∨ U = ⊤ := product_irred stab

end QV.Cofinite
