import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card

noncomputable section
namespace QV.Sixfold

open Finset

def chart : Fin 6 → ℤ × ℤ
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,-1)
  | 3 => (1,0)
  | 4 => (1,1)
  | 5 => (1,-1)

def diff (a : Fin 6 × Fin 6) : ℤ × ℤ :=
  ((chart a.1).1 - (chart a.2).1, (chart a.1).2 - (chart a.2).2)

def table (d : ℤ × ℤ) : Finset (Fin 6 × Fin 6) := univ.filter fun i => diff i = d

theorem multiplicity :
    ∀ i : Fin 6 × Fin 6,
       ((table (diff i)).card = 4 ↔ diff i = (0,1) ∨ diff i = (0,-1)) ∧
       (diff i ≠ (0,0) → (table (diff i)).card ≤ 4) := by decide +kernel

theorem row_counts :
    (table (0,1)).card = 4 ∧ (table (0,-1)).card = 4 ∧ (table (0,0)).card = 6 ∧
    (table (0,2)).card = 2 ∧ (table (1,0)).card = 3 ∧
    (table (1,1)).card = 2 ∧ (table (1,2)).card = 1 := by decide +kernel

variable {K : Type*} [DecidableEq K]

def hits (z : ℤ × ℤ → K) (b : K) : Finset (Fin 6 × Fin 6) :=
  univ.filter fun i => z (diff i) = b

theorem hit_table (z : ℤ × ℤ → K) (hz : ∀ i j, z (diff i) = z (diff j) → diff i = diff j)
    (j : Fin 6 × Fin 6) : hits z (z (diff j)) = table (diff j) := by
  ext i
  simp only [hits,table,mem_filter,mem_univ,true_and]
  exact ⟨hz i j,congrArg z⟩

theorem recovery (z : ℤ × ℤ → K) (hz : ∀ i j, z (diff i) = z (diff j) → diff i = diff j)
    (b : K) (hne : b ≠ z (0,0)) (hc : 4 ≤ (hits z b).card) :
    b = z (0,1) ∨ b = z (0,-1) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (hits z b).card by omega)
  obtain ⟨_,rfl⟩ := mem_filter.mp hj
  rw [hit_table z hz j] at hc
  have hle := (multiplicity j).2 (fun h => hne (congrArg z h))
  exact ((multiplicity j).1.mp (by omega)).imp (congrArg z) (congrArg z)

end QV.Sixfold
