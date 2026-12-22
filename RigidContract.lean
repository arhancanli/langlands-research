import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel

/-! An explicit equivariant contraction on the endomorphisms of the
matrix algebra. It recovers an inner implementer for every derivation. -/
noncomputable section
namespace QV.Rigidity
open Matrix Finset

abbrev Mat (ι K : Type) := Matrix ι ι K
abbrev Operator (ι K : Type) [Field K] := Mat ι K →ₗ[K] Mat ι K
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def unitM (i j : ι) : Mat ι K := single i j 1

theorem basis_entry (C D : Mat ι K) (i j k l : ι) :
    (C * unitM (K:=K) i j * D : Mat ι K) k l = C k i * D j l := by
  rw [Matrix.mul_apply]
  unfold unitM
  rw [sum_eq_single j] <;> simp +contextual

theorem sandwich_basis (C D : Mat ι K) (i j : ι) :
    C * unitM i j * D = ∑ k, ∑ l, (C k i * D j l) • unitM k l := by
  calc
    C * unitM i j * D = ∑ k, ∑ l, single k l ((C * unitM (K:=K) i j * D : Mat ι K) k l) := matrix_eq_sum_single _
    _ = _ := by
      simp only [basis_entry]
      simp only [unitM,smul_single,smul_eq_mul,mul_one]

def contraction (X : Operator ι K) := ∑ i, ∑ j, X (unitM i j) * unitM j i

omit [DecidableEq ι] in
theorem switch_four (f : ι → ι → ι → ι → Mat ι K) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  let g : (ι × ι) → (ι × ι) → Mat ι K := fun p q => f p.1 p.2 q.1 q.2
  have h : (∑ p, ∑ q, g p q) = ∑ q, ∑ p, g p q := sum_comm
  simpa only [Fintype.sum_prod_type,g] using h

theorem interchange (X : Operator ι K) (B C D : Mat ι K) :
    (∑ i, ∑ j, X (C * unitM i j * D) * B * unitM j i) =
    ∑ k, ∑ l, X (unitM k l) * B * (D * unitM l k * C) := by
  simp only [sandwich_basis,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum]
  rw [switch_four]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  simp only [smul_mul_assoc,mul_smul_comm,mul_comm (C k _)]

theorem contract_left (X : Operator ι K) (A : Mat ι K) :
    (∑ i, ∑ j, X (A * unitM i j) * unitM j i) = contraction X * A := by
  simpa only [contraction,one_mul,mul_one,Finset.sum_mul,mul_assoc]
    using interchange X 1 A 1

theorem contract_change (X Y : Operator ι K) (g h : Mat ι K) (hh : h*g = 1)
    (he : ∀ a, Y a = g * X (h*a*g) * h) :
    contraction Y = g * contraction X * h := by
  unfold contraction
  simp only [he, mul_assoc]
  have eq := interchange X h h g
  simp only [mul_assoc,← mul_assoc h g,hh,one_mul] at eq
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc] at eq ⊢
  simpa only [Finset.mul_sum,mul_assoc] using congrArg (g * ·) eq

theorem contraction_sub (X Y : Operator ι K) :
    contraction (X-Y) = contraction X - contraction Y := by
  simp only [contraction,LinearMap.sub_apply,sub_mul,sum_sub_distrib]

def Leibniz (X : Operator ι K) : Prop := ∀ a b, X (a*b) = X a * b + a * X b

theorem contract_derivation {X : Operator ι K} (h : Leibniz X) (A : Mat ι K) :
    contraction X * A = Fintype.card ι • X A + A * contraction X := by
  rw [← contract_left]
  unfold Leibniz at h
  simp only [h,add_mul,mul_assoc,unitM,single_mul_single_same,one_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp only [← Finset.mul_sum,sum_single_one,mul_one,sum_const,card_univ]
  · simp only [contraction,unitM,Finset.mul_sum]

end QV.Rigidity
