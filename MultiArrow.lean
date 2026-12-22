import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! A bidiagonal matrix with its first column replaced. This
determinant computation works over every commutative ring. -/
namespace QV.Multiplicities
open Matrix Finset
variable {R : Type*} [CommRing R] {k : ℕ}

def shift (u : Fin k → R) : Matrix (Fin (k+1)) (Fin (k+1)) R :=
  Matrix.of fun i j => Fin.cases 0 (fun t => if i = t.castSucc then u t else 0) j

def upper (u : Fin k → R) := 1 - shift u

def arrow (b : Fin (k+1) → R) (u : Fin k → R) := (upper u).updateCol 0 b

def path (u : Fin k → R) : Fin (k+1) → R :=
  Fin.induction 1 (fun i t => t * u i)

theorem path_zero (u : Fin k → R) : path u 0 = 1 := by simp [path]
theorem path_step (u : Fin k → R) (i : Fin k) :
    path u i.succ = path u i.castSucc * u i := by simp [path]

theorem shift_zero (u : Fin k → R) (i j : Fin (k+1)) (h : j ≤ i) :
    shift u i j = 0 := by
  cases j using Fin.cases with
  | zero => simp [shift]
  | succ j =>
    have hn : i ≠ j.castSucc := fun e => (not_le.mpr (show j.castSucc < j.succ from Fin.castSucc_lt_succ)) (e ▸ h)
    simp [shift, hn]

theorem upper_det (u : Fin k → R) : (upper u).det = 1 := by
  have ht : (upper u).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [upper, one_apply, shift_zero u i j h.le, h.ne']
  rw [det_of_isUpperTriangular ht]
  apply prod_eq_one
  intro i _
  simp [upper, shift_zero u i i le_rfl]

theorem path_left (u : Fin k → R) :
    path u ᵥ* upper u = Pi.single 0 1 := by
  rw [upper, vecMul_sub, vecMul_one]
  funext j
  cases j using Fin.cases with
  | zero => simp [shift, vecMul, dotProduct, path_zero]
  | succ j =>
    simp [shift, vecMul, dotProduct, path_step, mul_ite]

theorem arrow_det (b : Fin (k+1) → R) (u : Fin k → R) :
    (arrow b u).det = path u ⬝ᵥ b := by
  have e := dotProduct_mulVec (path u) (upper u) (cramer (upper u) b)
  rw [mulVec_cramer,upper_det,one_smul,path_left,single_dotProduct,one_mul,
    cramer_apply] at e
  exact e.symm

theorem arrow_param (b : Fin (k+1) → R) : Function.Injective (arrow b) := by
  intro u v h
  funext i
  have e := congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) R =>
    M i.castSucc i.succ) h
  simpa [arrow, upper, shift, Matrix.updateCol_apply, Fin.succ_ne_zero,
    Matrix.one_apply, (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne] using e

theorem path_tail (u : Fin (k+1) → R) (j : Fin (k+1)) :
    path u j.succ = u 0 * path (Fin.tail u) j := by
  induction j using Fin.induction with
  | zero => rw [path_step,Fin.castSucc_zero,path_zero,path_zero,one_mul,mul_one]
  | succ j ih =>
    rw [path_step u, path_step (Fin.tail u), ← mul_assoc]
    rw [← ih]
    rfl

theorem arrow_step (b : Fin (k+2) → R) (u : Fin (k+1) → R) :
    (arrow b u).det = b 0 + u 0 * (arrow (Fin.tail b) (Fin.tail u)).det := by
  rw [arrow_det, arrow_det, dotProduct, Fin.sum_univ_succ, path_zero, one_mul]
  simp only [path_tail, mul_assoc, dotProduct, Finset.mul_sum, Fin.tail_def]

theorem arrow_last (b : Fin 1 → R) (u : Fin 0 → R) :
    (arrow b u).det = b 0 := by rw [arrow_det]; simp [dotProduct,path_zero]

end QV.Multiplicities
