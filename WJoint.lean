import Mathlib.GroupTheory.Index

noncomputable section
namespace QV.Wild

variable {P R G H : Type*} [Group P] [Group R] [Group G] [Group H]

/-- A finite-index kernel for all inertia representations after finitely
many distinct restrictions have been identified. -/
theorem finitely_many_kernels {ι : Type*} (T : ι → Subgroup P)
    (hf : (Set.range T).Finite) (hi : ∀ i, (T i).index ≠ 0) : (⨅ i, T i).index ≠ 0 := by
  let f : Set.range T → Subgroup P := fun s => s.1
  let _ := hf.fintype
  have heq : (⨅ i, T i) = ⨅ s, f s := by
    apply le_antisymm
    · apply le_iInf
      rintro ⟨x,i,rfl⟩
      exact iInf_le T i
    · exact le_iInf fun i => iInf_le f ⟨_,i,rfl⟩
  rw [heq]
  apply Subgroup.index_iInf_ne_zero
  rintro ⟨_,i,rfl⟩
  exact hi i

theorem quotient_lift (f : G →* P) (q : P →* R) (ι : H →* G)
    (a : H →* P) (ha : f.comp ι = a) :
    (q.comp f).comp ι = q.comp a := by rw [MonoidHom.comp_assoc,ha]

theorem image_surjectivity (f : G →* P) (ι : H →* G) (a : H →* P)
    (ha : f.comp ι = a) (hs : Function.Surjective a) : Function.Surjective f := by
  intro x
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨ι y,DFunLike.congr_fun ha y⟩

theorem geometric_equality (f : G →* P) (ι : H →* G) (a : H →* P)
    (ha : f.comp ι = a) (ρ : P →* R) (A : Subgroup G) (B : Subgroup H)
    (hs : ∀ x ∈ B, ι x ∈ A)
    (ht : ∀ y ∈ A, ρ (f y) = 1) (hb : B.map a = ρ.ker) :
    A.map f = B.map a := by
  apply le_antisymm
  · rw [hb]
    rintro _ ⟨y,hy,rfl⟩
    exact ht y hy
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨ι x,hs x hx,DFunLike.congr_fun ha x⟩

theorem test_containment (A B : Subgroup P)
    (hsep : ∀ x ∉ B, ∃ U : Subgroup P, B ≤ U ∧ x ∉ U ∧ U.index ≠ 0)
    (h : ∀ U : Subgroup P, U.index ≠ 0 → B ≤ U → A ≤ U) : A ≤ B := by
  intro x hx
  by_contra hn
  obtain ⟨U,hb,hm,hi⟩ := hsep x hn
  exact hm (h U hi hb hx)

end QV.Wild
