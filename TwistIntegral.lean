import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace QV.Twists

open Matrix
open scoped nonZeroDivisors

variable {R K I J : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Fintype I] [Fintype J]

theorem integral_multiple (Z : Matrix I J K) :
    ∃ d : R, d ≠ 0 ∧ ∃ Y : Matrix I J R, Y.map (algebraMap R K) = d • Z := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun ij : I × J => Z ij.1 ij.2)
  refine ⟨d.val,nonZeroDivisors.ne_zero d.property, ?_⟩
  refine ⟨Matrix.of (fun i j => (hd (i,j)).choose),?_⟩
  ext i j
  exact (hd (i,j)).choose_spec

theorem fraction_left [DecidableEq I] (Z : Matrix J I K)
    (h : Function.Injective Z.mulVec) :
    ∃ Y : Matrix I J K, Y * Z = 1 := by
  classical
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective (toLin' Z)
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨toLin'.symm f,toLin'.injective ?_⟩
  rw [toLin'_mul,LinearEquiv.apply_symm_apply,hf,toLin'_one]

theorem denominator_left [DecidableEq I] (A : Matrix J I R)
    (h : Function.Injective (A.map (algebraMap R K)).mulVec) :
    ∃ d : R, d ≠ 0 ∧ ∃ B : Matrix I J R, B*A = d • (1 : Matrix I I R) := by
  obtain ⟨Y,hY⟩ := fraction_left _ h
  obtain ⟨d,hd,B,hb⟩ := integral_multiple (R:=R) Y
  refine ⟨d,hd,B, Matrix.map_injective (IsFractionRing.injective R K) ?_⟩
  change (B*A).map _ = (d • (1 : Matrix I I R)).map _
  rw [Matrix.map_mul,hb,Matrix.smul_mul,hY,
    Matrix.map_smul _ _ (fun x => by rw [smul_eq_mul,_root_.map_mul,Algebra.smul_def]),
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [IsDomain R] in
theorem injective_reduction {k : Type*} [Field k] [DecidableEq I]
    (A : Matrix J I R) (B : Matrix I J R) (d : R) (h : B*A = d • (1 : Matrix I I R))
    (f : R →+* k) (hf : f d ≠ 0) (x : I → k)
    (hx : (A.map f) *ᵥ x = 0) : x=0 := by
  have he : (B.map f * A.map f) = (f d) • (1 : Matrix I I k) := by
    rw [← Matrix.map_mul,h]
    ext i j
    simp [map_apply,Matrix.one_apply,apply_ite f]
  have hz := congrArg (fun v => B.map f *ᵥ v) hx
  rw [mulVec_mulVec,he,smul_mulVec,one_mulVec,mulVec_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_left hf

end QV.Twists
