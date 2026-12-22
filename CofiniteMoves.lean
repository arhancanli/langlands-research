import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
namespace QV.Cofinite

/-! Model the product of two standard representations on a
rectangular matrix. Elementary determinant-one differences
allow access to all its matrix entries. -/

open Matrix
variable {I J K : Type*} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [Field K]

def Stable (S : Submodule K (Matrix I J K)) :=
  ∀ (g : Matrix I I K) (h : Matrix J J K), g.det = 1 → h.det = 1 →
    ∀ B ∈ S, g * B * hᵀ ∈ S

def rowDiff (k i : I) (B : Matrix I J K) := transvection k i (1:K) * B - B

def colDiff (l j : J) (B : Matrix I J K) := B * (transvection l j (1:K))ᵀ - B

variable {S : Submodule K (Matrix I J K)} (stab : Stable S) {B : Matrix I J K}

include stab in
theorem row_closed (m : B ∈ S) {k i : I} (ne : k ≠ i) : rowDiff k i B ∈ S := by
  have h := stab _ 1 (det_transvection_of_ne _ _ ne 1) det_one B m
  exact S.sub_mem (by simpa using h) m

include stab in
theorem col_closed (m : B ∈ S) {l j : J} (ne : l ≠ j) : colDiff l j B ∈ S := by
  have h := stab 1 _ det_one (det_transvection_of_ne _ _ ne 1) B m
  exact S.sub_mem (by simpa using h) m

omit [Fintype J] [DecidableEq J] in
theorem row_at (k i : I) :
    rowDiff k i B = single k i (1:K) * B := by
  unfold rowDiff transvection
  rw [Matrix.add_mul,Matrix.one_mul,add_sub_cancel_left]

omit [Fintype I] [DecidableEq I] in
theorem col_at (l j : J) :
    colDiff l j B = B * single j l (1:K) := by
  unfold colDiff transvection
  rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_single,
    Matrix.mul_add,Matrix.mul_one,add_sub_cancel_left]

theorem pick (i k : I) (j l : J) :
    colDiff l j (rowDiff k i B) = single k l (B i j) := by
  rw [col_at,row_at,Matrix.single_mul_mul_single,one_mul,mul_one]

include stab in
theorem isolate_single (m : B ∈ S) {i k : I} {j l : J}
    (ne : B i j ≠ 0) (hi : k ≠ i) (hj : l ≠ j) : single k l 1 ∈ S := by
  have h := col_closed stab (row_closed stab m hi) hj
  rw [pick] at h
  simpa [smul_single,ne] using S.smul_mem (B i j)⁻¹ h

end QV.Cofinite
