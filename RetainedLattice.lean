import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace QV.Retained

/-! Removing the central quotient in the one-place finiteness step. -/
variable {K R A B I J : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup A] [Module K A] [Module R A] [IsScalarTower K R A]
  [AddCommGroup B] [Module K B] [Module R B] [IsScalarTower K R B]

/-- Replace the full R-span by the linear span of homogeneous translates. -/
theorem expand_orbit (T : Set R) (hT : Submodule.span K T = ⊤) (U : Set B) :
    (Submodule.span R U).restrictScalars K =
    Submodule.span K {y | ∃ r ∈ T, ∃ u ∈ U, r • u = y} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro b hb
    change b ∈ Submodule.span R U at hb
    let W := Submodule.span K {y | ∃ r ∈ T, ∃ u ∈ U, r • u = y}
    suffices h : ∀ r : R, r • b ∈ W by simpa using h 1
    induction hb using Submodule.span_induction with
    | mem u hu =>
      intro r
      have hr : r ∈ Submodule.span K T := by rw [hT]; trivial
      induction hr using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x,hx,u,hu,rfl⟩
      | zero => simp
      | add x y _ _ ih jh => rw [add_smul]; exact W.add_mem ih jh
      | smul c x _ ih => rw [smul_assoc]; exact W.smul_mem c ih
    | zero => simp
    | add x y _ _ ih jh =>
      intro r
      rw [smul_add]
      exact W.add_mem (ih r) (jh r)
    | smul r x _ ih =>
      intro s
      rw [← mul_smul]
      exact ih (s * r)
  · rintro _ ⟨r,_,u,hu,rfl⟩
    exact (Submodule.span R U).smul_mem r (Submodule.subset_span hu)

omit [Algebra K R] [IsScalarTower K R A] [IsScalarTower K R B] in
/-- A lift of the coarse homogeneous slice either vanishes or differs
from the original homogeneous function by a central Hecke translation. -/
theorem transport_slice (c : I → J) (π : A →ₗ[R] B) (L : I → B →ₗ[K] A)
    (D : I → Submodule K A)
    (erase : ∀ i d x, x ∈ D d → c d ≠ c i → L i (π x) = 0)
    (shift : ∀ i d, c d = c i → ∃ z : R, ∀ x ∈ D d, L i (π x) = z • x)
    (i d : I) (x : A) (hx : x ∈ D d) :
    ∃ z : R, L i (π x) = z • x := by
  by_cases h : c d = c i
  · obtain ⟨z,hz⟩ := shift i d h
    exact ⟨z,hz x hx⟩
  · exact ⟨0,by rw [erase i d x hx h, zero_smul]⟩

theorem lift_finite_generators (π : A →ₗ[R] B) (L : I → B →ₗ[K] A)
    (T : Set R) (hT : Submodule.span K T = ⊤) (s : Finset A)
    (hgen : Submodule.span R (π '' (s : Set A)) = ⊤)
    (hlift : Submodule.span K (⋃ i, Set.range (L i)) = ⊤)
    (hshift : ∀ i r, r ∈ T → ∀ x ∈ s, ∃ z : R, L i (π (r • x)) = z • (r • x)) :
    Submodule.span R (s : Set A) = ⊤ := by
  let U := Submodule.span R (s : Set A)
  have incl : Submodule.span K (⋃ i, Set.range (L i)) ≤ U.restrictScalars K := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp hy
    have h : b ∈ (Submodule.span R (π '' (s : Set A))).restrictScalars K := by
      rw [hgen]; exact Submodule.mem_top
    rw [expand_orbit T hT] at h
    suffices hsub : Submodule.span K {v | ∃ r ∈ T, ∃ w ∈ π '' (s : Set A), r • w = v} ≤
        (U.restrictScalars K).comap (L i) from hsub h
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨z,hz⟩ := hshift i r hr x hx
    change L i (r • π x) ∈ U
    rw [← map_smul, hz]
    exact U.smul_mem z (U.smul_mem r (Submodule.subset_span hx))
  rw [hlift] at incl
  exact top_unique fun _ _ => incl Submodule.mem_top

/-- Coarse finite generation implies genuine finite generation.
The two span hypotheses on degrees say that functions are finite sums
of homogeneous terms before and after taking the lattice quotient. -/
theorem finite_from_coarsening [Module.Finite R B]
    (c : I → J) (π : A →ₗ[R] B) (L : I → B →ₗ[K] A)
    (D : I → Submodule K A) (T : Set R) (hT : Submodule.span K T = ⊤)
    (hgen : Submodule.span R (π '' {x | ∃ i, x ∈ D i}) = ⊤)
    (hlift : Submodule.span K (⋃ i, Set.range (L i)) = ⊤)
    (homog : ∀ r ∈ T, ∀ d x, x ∈ D d → ∃ i, r • x ∈ D i)
    (erase : ∀ i d x, x ∈ D d → c d ≠ c i → L i (π x) = 0)
    (shift : ∀ i d, c d = c i → ∃ z : R, ∀ x ∈ D d, L i (π x) = z • x) :
    Module.Finite R A := by
  have fg : (Submodule.span R (π '' {x | ∃ i, x ∈ D i})).FG := by
    rw [hgen]
    exact Module.Finite.fg_top
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  obtain ⟨s,hs,hf,he'⟩ := (Set.exists_subset_image_finite_and
      (f := π) (s := {x | ∃ i, x ∈ D i}) (p := fun a => Submodule.span R a = ⊤)).mp
      ⟨t,ht,t.finite_toSet,he.symm.trans hgen⟩
  refine Module.Finite.of_fg_top ⟨hf.toFinset,
    lift_finite_generators π L T hT _ (by rwa [hf.coe_toFinset]) hlift ?_⟩
  intro i r hr x hx
  obtain ⟨d,hd⟩ := hs (hf.mem_toFinset.mp hx)
  obtain ⟨j,hj⟩ := homog r hr d x hd
  exact transport_slice c π L D erase shift i j _ hj

end QV.Retained
