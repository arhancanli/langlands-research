import FormulaBasis

/-! A version of the exterior equations using the Clifford change of form.
The coefficient ring may be a polynomial ring. No inverse of a polynomial
is used for the conjugation, even at a degenerate alternating form. -/
namespace QV.Formula
open Module ExteriorAlgebra
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  (b : Basis I R M) (s : Finset I)

def pureEquations (x : ExteriorAlgebra R M) : Prop :=
  (∀ i ∈ s, ι R (b i) * x = 0) ∧
  (∀ i ∉ s, CliffordAlgebra.contractLeft (Q := 0) (b.coord i) x = 0)

theorem pure_supported {x : ExteriorAlgebra R M} (hx : pureEquations b s x)
    (t : Finset I) (ht : t ≠ s) : b.ExteriorAlgebra.coord t x = 0 := by
  by_cases hs : s ⊆ t
  · obtain ⟨i,hit,his⟩ := Finset.not_subset.mp (show ¬t ⊆ s from
      fun h => ht (Finset.Subset.antisymm h hs))
    have h : keep b i x = 0 := by simp [keep,hx.2 i his]
    simpa [h,hit] using (keep_coord b x t i).symm
  · obtain ⟨i,his,hit⟩ := Finset.not_subset.mp hs
    simpa [keep_of_wedge_zero b x i (hx.1 i his),hit] using keep_coord b x t i

theorem pure_scalar (x : ExteriorAlgebra R M) (hx : pureEquations b s x) :
    x = b.ExteriorAlgebra.coord s x • b.ExteriorAlgebra s := by
  apply b.ExteriorAlgebra.ext_elem
  intro t
  by_cases h : t = s
  · subst t
    simp [Basis.coord_apply]
  · have he := pure_supported b s hx t h
    rw [Basis.coord_apply] at he
    simp [he,Ne.symm h]

theorem pure_iff (x : ExteriorAlgebra R M) :
    pureEquations b s x ↔ ∃ a : R, x = a • b.ExteriorAlgebra s := by
  refine ⟨fun h => ⟨_,pure_scalar b s x h⟩, ?_⟩
  rintro ⟨a,rfl⟩
  constructor
  · intro i hi
    rw [mul_smul_comm, wedge_in b _ i hi, smul_zero]
  · intro i hi
    rw [map_smul, contract_out b _ i hi, smul_zero]

variable (K : LinearMap.BilinForm R M)
  (alt : K.toQuadraticMap = (0 : QuadraticForm R M) - 0)

def equations (x : ExteriorAlgebra R M) : Prop :=
  (∀ i ∈ s, ι R (b i) * x - CliffordAlgebra.contractLeft (Q := 0) (K (b i)) x = 0) ∧
  (∀ i ∉ s, CliffordAlgebra.contractLeft (Q := 0) (b.coord i) x = 0)

omit [LinearOrder I] in
include alt in
theorem conjugation (x : ExteriorAlgebra R M) :
    equations b s K (CliffordAlgebra.changeFormEquiv alt x) ↔ pureEquations b s x := by
  let e := CliffordAlgebra.changeFormEquiv alt
  have hc (i : I) : e (ι R (b i) * x) =
      ι R (b i) * e x - CliffordAlgebra.contractLeft (Q := 0) (K (b i)) (e x) :=
    CliffordAlgebra.changeForm_ι_mul alt _ _
  have hd (i : I) :
      e (CliffordAlgebra.contractLeft (Q := 0) (b.coord i) x) =
      CliffordAlgebra.contractLeft (Q := 0) (b.coord i) (e x) :=
    CliffordAlgebra.changeForm_contractLeft alt _ _
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨fun i hi => e.injective ((hc i).trans ((ha i hi).trans (map_zero e).symm)),
           fun i hi => e.injective ((hd i).trans ((hb i hi).trans (map_zero e).symm))⟩
  · rintro ⟨ha,hb⟩
    exact ⟨fun i hi => (hc i).symm.trans ((congrArg e (ha i hi)).trans (map_zero e)),
           fun i hi => (hd i).symm.trans ((congrArg e (hb i hi)).trans (map_zero e))⟩

theorem all_solutions (x : ExteriorAlgebra R M) :
    equations b s K x ↔ ∃! a : R,
      x = a • CliffordAlgebra.changeFormEquiv alt (b.ExteriorAlgebra s) := by
  let e := CliffordAlgebra.changeFormEquiv alt
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [conjugation b s K alt y, pure_iff]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a,map_smul e _ _,?_⟩
    intro c hc
    have he : a • b.ExteriorAlgebra s = c • b.ExteriorAlgebra s :=
      e.injective (hc.trans (map_smul e c _).symm)
    simpa using congrArg (b.ExteriorAlgebra.coord s) he.symm
  · rintro ⟨a,ha,_⟩
    exact ⟨a,e.injective (ha.trans (map_smul e _ _).symm)⟩

theorem divisible_solution (x : ExteriorAlgebra R M) (r : R)
    (he : equations b s K x) (hx : ∃ y : ExteriorAlgebra R M, x = r • y) :
    ∃ a : R, x = (r*a) • CliffordAlgebra.changeFormEquiv alt (b.ExteriorAlgebra s) := by
  let e := CliffordAlgebra.changeFormEquiv alt
  obtain ⟨c,hc,_⟩ := (all_solutions b s K alt x).mp he
  obtain ⟨y,hy⟩ := hx
  have h : c • b.ExteriorAlgebra s = r • e.symm y := by
    apply e.injective
    rw [map_smul,map_smul,e.apply_symm_apply]
    exact hc.symm.trans hy
  have hh := congrArg (b.ExteriorAlgebra.coord s) h
  have hc' : c = r * (b.ExteriorAlgebra.coord s (e.symm y)) := by simpa using hh
  exact ⟨_,hc.trans (by rw [hc'])⟩

end QV.Formula
