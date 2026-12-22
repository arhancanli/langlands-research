import SAMass
import SAClear

/-! A family of linear boundary tests may vary in both the spectral
point and the auxiliary level. Detection at every level forces a point
where no localized equation is solvable. -/
noncomputable section
open MeasureTheory LinearMap
open scoped InnerProductSpace
namespace QV.Simul

structure Boundary where
  R : Type
  [ring : CommRing R]
  M : Type
  [mg : AddCommGroup M]
  [mm : Module R M]
  N : Type
  [ng : AddCommGroup N]
  [nm : Module R N]
  M' : Type
  [mg' : AddCommGroup M']
  [mm' : Module R M']
  N' : Type
  [ng' : AddCommGroup N']
  [nm' : Module R N']
  t : R
  f : M →ₗ[R] M'
  g : N →ₗ[R] N'
  [lf : IsLocalizedModule (Submonoid.powers t) f]
  [lg : IsLocalizedModule (Submonoid.powers t) g]
  d : M →ₗ[R] N
  d' : M' →ₗ[R] N'
  natural : ∀ m, d' (f m) = g (d m)
  a : N

attribute [instance] Boundary.ring Boundary.mg Boundary.mm Boundary.ng Boundary.nm
  Boundary.mg' Boundary.mm' Boundary.ng' Boundary.nm' Boundary.lf Boundary.lg

def Boundary.detect (A : Boundary) (j : ℕ) : Prop :=
  ∃ φ : A.N →+ ℂ, (∀ x, φ (A.d x) = 0) ∧ φ ((A.t^j) • A.a) ≠ 0

def Boundary.solves (A : Boundary) : Prop := A.g A.a ∈ LinearMap.range A.d'

theorem detect_excludes_boundary (A : Boundary) {j : ℕ} (h : A.detect j) :
    (A.t^j) • A.a ∉ LinearMap.range A.d := by
  obtain ⟨φ,hφ,hn⟩ := h
  rintro ⟨x,hx⟩
  exact hn (hx ▸ hφ x)

theorem repeated_detection (A : Boundary) (h : ∀ n : ℕ, ∃ j ≥ n, A.detect j) :
    ¬ A.solves := by
  apply localization_obstruction A.t A.f A.g A.d A.d' A.natural
  intro k
  obtain ⟨j,hj,he⟩ := h k
  exact ⟨j,hj,detect_excludes_boundary A he⟩

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace X]
  {μ : Measure X} {T : E →L[ℂ] E} {v : E} {U : ℕ → Set X}
  {P : Set X → E →L[ℂ] F}

theorem test_obstruction {ι : Type*} [Countable ι]
    (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (ht : tests μ T v U P) (hm : ∀ n, MeasurableSet (U n))
    {O : Set X} (ho : μ (O ∩ U 1) ≠ 0)
    (A : X → ι → Boundary) (hd : ∀ i j, ∀ᵐ x ∂μ, x ∈ U j → (A x i).detect j) :
    ∃ x ∈ O, ∀ i, ¬ (A x i).solves := by
  obtain ⟨x,hx,h⟩ := common_detection hT ht hm ho
    (D := fun i j x => (A x i).detect j) hd
  refine ⟨x,hx, fun i => repeated_detection _ (fun k => ?_)⟩
  obtain ⟨j,hj,hj'⟩ := h k
  exact ⟨j,hj,hj' i⟩

end QV.Simul
