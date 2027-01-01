import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace QV.Equalize

open Matrix
open scoped Kronecker

variable {R I J : Type*} [Field R]

theorem diagonal_preserved (A : Matrix I I R) (B : Matrix J J R)
    (i : I) (j : J) (ha : A i i ≠ 0) (hb : B j j ≠ 0) :
    (A ⊗ₖ B) (i,j) (i,j) ≠ 0 := by
  rw [kronecker_apply]
  exact mul_ne_zero ha hb

theorem symmetric_tensor (A : Matrix I I R) (B : Matrix J J R)
    (ha : Aᵀ = A) (hb : Bᵀ = B) : (A ⊗ₖ B)ᵀ = (A ⊗ₖ B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h : A k i = A i k := congrArg (fun M : Matrix I I R => M i k) ha
  have g : B l j = B j l := congrArg (fun M : Matrix J J R => M j l) hb
  rw [transpose_apply, kronecker_apply, kronecker_apply, h, g]

theorem real_norm_diagonal (two : (2:R) = 0) (X : Matrix I I R) (i : I) :
    (X + Xᵀ) i i = 0 := by
  rw [Matrix.add_apply, transpose_apply, ← two_mul, two, zero_mul]

/-- In characteristic two a scalar multiple of the nonalternating
pairing represents the zero class only when the scalar vanishes. -/
theorem scalar_injection (two : (2:R) = 0) (C X : Matrix I I R)
    (i : I) (hc : C i i ≠ 0) (a : R)
    (h : a • C = X + Xᵀ) : a = 0 := by
  have he : (a • C) i i = 0 := h.symm ▸ real_norm_diagonal two X i
  exact (mul_eq_zero.mp he).resolve_right hc

end QV.Equalize
