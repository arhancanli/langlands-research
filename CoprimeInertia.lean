import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

namespace QV.Coprime
open Matrix

variable {A : Type*} [CommRing A] (I J : Type*) [DecidableEq I] [DecidableEq J]

def inertia (x : A) : Matrix (I ⊕ J) (I ⊕ J) A :=
  fromBlocks (x • (1 : Matrix I I A)) 0 0 1

variable [Fintype I] [Fintype J]

theorem inertia_mul (x y : A) :
    inertia I J x * inertia I J y = inertia I J (x*y) := by
  simp [inertia,fromBlocks_multiply,Matrix.mul_smul,smul_smul,mul_comm x y]

theorem inertia_pow (x : A) (a : ℕ) :
    inertia I J x ^ a = inertia I J (x^a) := by
  induction a with
  | zero => simp [inertia,fromBlocks_one]
  | succ a ih => rw [pow_succ,ih,inertia_mul,pow_succ]

theorem inertia_det (x : A) : (inertia I J x).det = x ^ Fintype.card I := by
  rw [inertia,det_fromBlocks_zero₂₁,det_smul,det_one,det_one,mul_one,mul_one]

variable {I J}

/-- The two Frobenius blocks may have arbitrary Jordan forms. -/
theorem tame_equation (F : Matrix I I A) (G : Matrix J J A) (x : A) (q : ℕ) (hx : x^q = x) :
    fromBlocks F 0 0 G * inertia I J x = inertia I J x ^ q * fromBlocks F 0 0 G := by
  rw [inertia_pow,hx]
  simp [inertia,fromBlocks_multiply,Matrix.mul_smul]

theorem infinitesimal (u : A) (hu : u^2 = 0) (a : ℕ) :
    (1+u)^a = 1 + (a : A)*u := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (a : A) * hu

theorem determinant_variation (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (u : A) (hu : u^2 = 0)
    (nz : u ≠ 0) (unit : IsUnit (Fintype.card I : A)) :
    (inertia I J (1+u)).det ≠ 1 := by
  rw [inertia_det,infinitesimal u hu]
  exact fun e => nz (unit.mul_right_eq_zero.mp (add_left_cancel (e.trans (add_zero (1 : A)).symm)))

end QV.Coprime
