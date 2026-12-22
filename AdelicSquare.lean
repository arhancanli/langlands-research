import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace QV.Adelic

open Matrix
open scoped Kronecker
variable {F ι : Type*} [Field F]

theorem equal_tensor_square {X Y : Matrix ι ι F} (hY : Y ≠ 0)
    (h : X ⊗ₖ X = Y ⊗ₖ Y) : ∃ a : F, a ^ 2 = 1 ∧ X = a • Y := by
  have hne : ∃ i j, Y i j ≠ 0 := by
    by_contra! hz
    exact hY (by ext i j; exact hz i j)
  obtain ⟨i,j,hy⟩ := hne
  have e (u v : ι) := congrArg (fun M => M (u,i) (v,j)) h
  have eq (u v : ι) : X u v * X i j = Y u v * Y i j := e u v
  have hx : X i j ≠ 0 := by
    intro hn
    have hz := eq i j
    rw [hn,zero_mul] at hz
    exact mul_ne_zero hy hy hz.symm
  refine ⟨Y i j / X i j, ?_, ?_⟩
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 hx), one_mul, sq, sq, eq]
  · ext u v
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hx, eq, mul_comm]

theorem tensor_square_kernel [Nonempty ι] [DecidableEq ι] {X : Matrix ι ι F}
    (h : X ⊗ₖ X = 1) : ∃ a : F, a ^ 2 = 1 ∧ X = a • (1 : Matrix ι ι F) := by
  have hne : (1 : Matrix ι ι F) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro he
    have h0 := congrArg (fun M => M i i) he
    simp at h0
  apply equal_tensor_square hne
  simpa using h

theorem repeated_square {B : Type*} [Nonempty B] [DecidableEq B]
    {X Y : Matrix ι ι F} (hY : Y ≠ 0)
    (h : (1 : Matrix B B F) ⊗ₖ (X ⊗ₖ X) = (1 : Matrix B B F) ⊗ₖ (Y ⊗ₖ Y)) :
    ∃ a : F, a ^ 2 = 1 ∧ X = a • Y := by
  obtain ⟨b⟩ := ‹Nonempty B›
  apply equal_tensor_square hY
  ext i j
  have he := congrArg (fun M => M (b,i) (b,j)) h
  simpa only [kronecker_apply, one_apply_eq, one_mul] using he

end QV.Adelic
