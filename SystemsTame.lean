import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
namespace QV.Systems

open Matrix
open scoped Kronecker

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

theorem rank_from_intertwiner_le (A B S T : Matrix I I k)
    (e : S*T = 1) (h : A*S = S*B) : A.rank ≤ B.rank := by
  calc
    A.rank = ((S*B)*T).rank := by rw [← h, mul_assoc, e, mul_one]
    _ ≤ (S*B).rank := rank_mul_le_left _ _
    _ ≤ B.rank := rank_mul_le_right _ _

theorem push_power (A B S : Matrix I I k) (h : A*S = S*B) (m : ℕ) :
    A^m*S = S*B^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

theorem intertwiner_inverse (A B S T : Matrix I I k)
    (e : S*T = 1) (f : T*S = 1) (h : A*S = S*B) : B*T = T*A := by
  calc
    B*T = T*(S*B)*T := by rw [← mul_assoc T S B, f, one_mul]
    _ = T*A := by rw [← h, ← mul_assoc T A S, mul_assoc, e, mul_one]

theorem tensor_intertwines (A B S : Matrix I I k)
    (h : A*S = S*B) :
    (A ⊗ₖ (1 : Matrix I I k)) * (S ⊗ₖ (1 : Matrix I I k)) =
    (S ⊗ₖ (1 : Matrix I I k)) * (B ⊗ₖ (1 : Matrix I I k)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h]

theorem swapped (A B : Matrix I I k) :
    reindexAlgEquiv k k (Equiv.prodComm I I) (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨u,v⟩
  change A j v * B i u = B i u * A j v
  exact mul_comm _ _

/-- The two tensor ladders have identical rank functions when the
single nonzero monodromy operator is moved to the opposite tensor factor. -/
theorem moved_monodromy (A B S T : Matrix I I k) (m : ℕ)
    (e : S*T = 1) (f : T*S = 1) (h : A*S = S*B) :
    ((A ⊗ₖ (1 : Matrix I I k))^m).rank =
    (((1 : Matrix I I k) ⊗ₖ B)^m).rank := by
  let U := S ⊗ₖ (1 : Matrix I I k)
  let V := T ⊗ₖ (1 : Matrix I I k)
  have he : U*V = 1 := by
    unfold U V
    rw [← mul_kronecker_mul, e, one_mul, one_kronecker_one]
  have hf : V*U = 1 := by
    unfold U V
    rw [← mul_kronecker_mul, f, one_mul, one_kronecker_one]
  have h' := intertwiner_inverse A B S T e f h
  have h1 := rank_from_intertwiner_le _ _ U V he (push_power _ _ _ (tensor_intertwines _ _ _ h) m)
  have h2 := rank_from_intertwiner_le _ _ V U hf (push_power _ _ _ (tensor_intertwines _ _ _ h') m)
  rw [le_antisymm h1 h2, ← swapped B (1 : Matrix I I k), ← map_pow, coe_reindexAlgEquiv,
    rank_reindex]

end QV.Systems
