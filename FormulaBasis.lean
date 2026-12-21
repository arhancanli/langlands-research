import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! Exterior-algebra coordinate projections over a commutative ring.
A wedge condition forces a basis index in, a contraction condition forces it out. -/
namespace QV.Formula
open Module ExteriorAlgebra Set.powersetCard
variable {R M ι' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι']
  (b : Basis ι' R M)

theorem contraction_vanishes {n : ℕ} (a : Module.Dual R M) (v : Fin n → M)
    (h : ∀ i, a (v i) = 0) :
    CliffordAlgebra.contractLeft (Q := 0) a (ιMulti R n v) = 0 := by
  induction n with
  | zero =>
    rw [ιMulti_zero_apply]
    exact CliffordAlgebra.contractLeft_one _ _
  | succ n ih =>
    rw [ιMulti_succ_apply]
    change CliffordAlgebra.contractLeft a
      (CliffordAlgebra.ι (0 : QuadraticForm R M) (v 0) * _) = 0
    rw [CliffordAlgebra.contractLeft_ι_mul, h, ih (Matrix.vecTail v) (fun i => h i.succ)]
    simp

theorem contract_out (s : Finset ι') (i : ι') (hi : i ∉ s) :
    CliffordAlgebra.contractLeft (Q := 0) (b.coord i) (b.ExteriorAlgebra s) = 0 := by
  rw [basis_apply_ofCard b (s := s) rfl]
  apply contraction_vanishes
  intro j
  let u := ofCard (s := s) rfl
  have ne : (ofFinEmbEquiv.symm u) j ≠ i :=
    fun h => hi ((mem_range_ofFinEmbEquiv_symm_iff_mem u i).mp ⟨j,h⟩)
  simp only [Function.comp_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact ite_eq_right ne

theorem wedge_in (s : Finset ι') (i : ι') (hi : i ∈ s) :
    ι R (b i) * b.ExteriorAlgebra s = 0 := by
  let u := ofCard (s := s) rfl
  let v : Fin s.card → M := b ∘ (ofFinEmbEquiv.symm u)
  let t : Fin (s.card+1) → M := Fin.cons (b i) v
  obtain ⟨j,hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem u i).mpr hi
  have h : ¬ Function.Injective t := by
    intro ht
    apply Fin.succ_ne_zero j
    apply ht
    simp [t,v,hj]
  have he := ιMulti_eq_zero_of_not_inj (R := R) h
  rw [ιMulti_succ_apply] at he
  rw [basis_apply_ofCard b (s := s) rfl]
  simpa [t,Matrix.vecTail] using he

noncomputable def keep (i : ι') : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  (LinearMap.mulLeft R (ι R (b i))).comp (CliffordAlgebra.contractLeft (Q := 0) (b.coord i))

omit [LinearOrder ι'] in
theorem keep_of_wedge_zero (x : ExteriorAlgebra R M) (i : ι')
    (h : ι R (b i) * x = 0) : keep b i x = x := by
  have he := CliffordAlgebra.contractLeft_ι_mul (Q := 0) (b.coord i) (b i) x
  change CliffordAlgebra.contractLeft (b.coord i) (ι R (b i) * x) =
    b.coord i (b i) • x - keep b i x at he
  rw [h,map_zero,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,one_smul] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem keep_basis (s : Finset ι') (i : ι') :
    keep b i (b.ExteriorAlgebra s) = if i ∈ s then b.ExteriorAlgebra s else 0 := by
  split
  next h => exact keep_of_wedge_zero b _ i (wedge_in b s i h)
  next h => simp [keep,contract_out b s i h]

theorem keep_coord (x : ExteriorAlgebra R M) (s : Finset ι') (i : ι') :
    b.ExteriorAlgebra.coord s (keep b i x) =
      if i ∈ s then b.ExteriorAlgebra.coord s x else 0 := by
  let p := b.ExteriorAlgebra.coord s
  have he : p.comp (keep b i) = if i ∈ s then p else 0 := by
    apply b.ExteriorAlgebra.ext
    intro t
    rw [LinearMap.comp_apply, keep_basis]
    by_cases ht : t = s
    · subst t
      split <;> simp
    · by_cases hu : i ∈ t <;> by_cases hv : i ∈ s <;>
        simp [hu,hv,p,Basis.coord_apply,Basis.repr_self,ht]
  have hh := LinearMap.congr_fun he x
  split <;> rename_i h <;> simpa [p,h] using hh

end QV.Formula
