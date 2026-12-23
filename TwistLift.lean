import TwistIntegral
import TwistIntersection
import Mathlib.Order.Filter.Basic

noncomputable section
namespace QV.Twists

open Matrix Filter

variable {R K I J L : Type*} [CommRing R] [IsDomain R] [Fintype I]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {k : L → Type*} [∀ j, Field (k j)]
    {l : Filter L} [l.NeBot]

theorem lift_kernel (A : Matrix J I R) [Fintype J]
    (f : ∀ j, R →+* k j)
    (hsep : ∀ d : R, d ≠ 0 → ∀ᶠ j in l, f j d ≠ 0)
    (h : ∀ᶠ j in l, ∃ x : I → k j, x ≠ 0 ∧ A.map (f j) *ᵥ x=0) :
    ∃ x : I → K, x ≠ 0 ∧ A.map (algebraMap R K) *ᵥ x=0 := by
  classical
  by_contra! hv
  have hi : Function.Injective (A.map (algebraMap R K)).mulVec := by
    intro x y hxy
    by_contra hne
    apply hv (x-y) (sub_ne_zero.mpr hne)
    rw [mulVec_sub,hxy,sub_self]
  obtain ⟨d,hd,B,hB⟩ := denominator_left A hi
  obtain ⟨j,hdj,x,hx,hxj⟩ := ((hsep d hd).and h).exists
  exact hx (injective_reduction A B d hB (f j) hdj x hxj)

def row (A : Matrix J I K) (j : J) : (I → K) →ₗ[K] K :=
  (LinearMap.proj j).comp A.mulVecLin

theorem all_equations (A : Matrix J I R) (f : ∀ j, R →+* k j)
    (hsep : ∀ d : R, d ≠ 0 → ∀ᶠ j in l, f j d ≠ 0)
    (h : ∀ s : Finset J, ∀ᶠ j in l, ∃ x : I → k j, x ≠ 0 ∧
      ∀ t ∈ s, (A.map (f j) *ᵥ x) t = 0) :
    ∃ x : I → K, x ≠ 0 ∧ A.map (algebraMap R K) *ᵥ x = 0 := by
  classical
  let S := fun j => LinearMap.ker (row (A.map (algebraMap R K)) j)
  obtain ⟨s,hs⟩ := finite_intersection S
  let B : Matrix (↥s) I R := A.submatrix Subtype.val id
  have hB : ∀ᶠ j in l, ∃ x : I → k j, x ≠ 0 ∧ B.map (f j) *ᵥ x=0 := by
    filter_upwards [h s] with j hj
    obtain ⟨x,hx,he⟩ := hj
    exact ⟨x,hx,funext fun t => he t t.property⟩
  obtain ⟨x,hx,hxB⟩ := lift_kernel (K:=K) B f hsep hB
  have hxs : x ∈ meet S s := by
    rw [meet_spec]
    intro j hj
    exact congrFun hxB ⟨j,hj⟩
  exact ⟨x,hx,funext (fun j => hs x hxs j)⟩

end QV.Twists
