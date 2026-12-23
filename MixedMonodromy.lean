import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Mixed

open Matrix
open scoped Kronecker

variable {R I J : Type*} [CommRing R] [DecidableEq I] [DecidableEq J]

def mono (x : Matrix I I R) (y : Matrix J J R) : Matrix (I × J) (I × J) R :=
  x ⊗ₖ (1 : Matrix J J R) + (1 : Matrix I I R) ⊗ₖ y

def swap12 (I : Type*) : (I × I × I) ≃ (I × I × I) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swap13 (I : Type*) : (I × I × I) ≃ (I × I × I) where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

theorem left_flip (A B C : Matrix I I R) :
    reindexRingEquiv R (swap12 I) (mono A (mono B C)) = mono B (mono A C) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [swap12,reindex_apply,mono,one_apply]
  split_ifs <;> simp_all; ring

theorem right_flip (A B C : Matrix I I R) :
    reindexRingEquiv R (swap13 I) (mono A (mono B C)) = mono C (mono B A) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [swap13,reindex_apply,mono,one_apply]
  split_ifs <;> simp_all; ring

/-- Both tensor comparisons use the same second factor on the right. -/
theorem common_auxiliary (D E A B : Matrix I I R) (k : ℕ) :
    let T := mono D E
    reindexRingEquiv R (swap12 I) ((mono D (mono A E)) ^ k) = (mono A T)^k ∧
    reindexRingEquiv R (swap13 I) ((mono E (mono D B)) ^ k) = (mono B T)^k := by
  dsimp only
  rw [map_pow,map_pow,left_flip,right_flip]
  exact ⟨rfl,rfl⟩

end QV.Mixed
