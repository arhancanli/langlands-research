import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
namespace QV.Sextic

open Matrix
open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient by virtual spectra that are units at one after every allowed
twist. These statements use only the resulting module relations. -/
def Separates (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (e : M) : Prop := ∀ a : R, a • e = 0 → a = 0

def Detects {T : Type*} [CommRing T] (φ : R →+* T) (e : M) : Prop :=
  ∀ a : R, a • e = 0 → φ a = 0

theorem detects_of_separates {T : Type*} [CommRing T] (φ : R →+* T) (e : M)
    (h : Separates R e) : Detects φ e :=
  fun a ha => by rw [h a ha, map_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_system (A : Matrix ι ι R) (v : ι → M)
    (h : ∀ i, ∑ j, A i j • v j = 0) (k : ι) : A.det • v k = 0 := by
  have hsum : ∑ i, A.adjugate k i • (∑ j, A i j • v j) = 0 := by simp [h]
  simp_rw [Finset.smul_sum, ← mul_smul] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul] at hsum
  simpa [Matrix.smul_apply, Matrix.one_apply, ite_smul] using hsum

theorem separated_det (A : Matrix ι ι R) (v : ι → M)
    (h : ∀ i, ∑ j, A i j • v j = 0) (k : ι) (hv : Separates R (v k)) : A.det = 0 :=
  hv _ (weighted_system A v h k)

def comparison (u v x y : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, u, u*v, u + u*v + u^2*v;
     1, 1, 1, 1 + u + u*v;
     x*y, y, x, 1 + x^2*u + y^2*u*v;
     x*(x-y) + v*y*(y-x), x*(1-y) + u*v*x*y*(y-1),
       v*y*(1-x) + u*v*x*y*(x-1), 0]

theorem constant_det (x y : R) :
    (comparison 0 0 x y).det = x * (x - 1) * (y - 1) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, comparison, Matrix.det_fin_three, Matrix.submatrix_apply]
  ring

theorem compare_specialize {T : Type*} [CommRing T] (φ : R →+* T) (u v x y : R)
    (hu : φ u = 0) (hv : φ v = 0) :
    φ (comparison u v x y).det = φ x * (φ x - 1) * (φ y - 1) := by
  rw [φ.map_det, ← constant_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparison, hu, hv]

theorem three_distinct_excluded {T : Type*} [CommRing T] [IsDomain T]
    (φ : R →+* T) (u v x y : R)
    (hu : φ u = 0) (hv : φ v = 0) (hx : φ x ≠ 0)
    (hx1 : φ x ≠ 1) (hy1 : φ y ≠ 1) (m : Fin 4 → M)
    (he : Detects φ (m 3)) (h : ∀ i, ∑ j, comparison u v x y i j • m j = 0) :
    False := by
  have e := compare_specialize φ u v x y hu hv
  rw [he _ (weighted_system _ m h 3)] at e
  exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hx1)) (sub_ne_zero.mpr hy1) e.symm


end QV.Sextic
