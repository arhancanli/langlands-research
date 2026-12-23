import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section
namespace QV.Trial

open Matrix

abbrev Tab (n m : ℕ) := Matrix (Fin n) (Fin m) ℕ

/-- Rows run over the ground field and columns over the cubic field. -/
def freeRow : Tab 1 3 := !![1,1,1]
def fixedRows : Tab 3 2 := !![1,0; 0,1; 1,1]
def pairs : Tab 3 1 := freeRowᵀ
def triples : Tab 2 3 := fixedRowsᵀ

def adjacent : Tab 3 3 := !![0,1,1; 1,0,1; 1,1,0]
def long : Tab 3 3 := !![0,0,1; 0,0,1; 1,1,1]
def both : Tab 2 2 := !![1,1; 1,1]
def coeff : Tab 1 1 := !![2]
def flipLarge : Tab 3 3 := !![0,1,0;1,0,0;0,0,1]
def flipSmall : Tab 2 2 := !![0,1;1,0]

variable {n m : ℕ}

def balance (b : Tab n m) (p : Tab n n) (q : Tab m m) (s : Tab n n) (t : Tab m m) : Prop :=
  b * bᵀ = 1 + p ∧ bᵀ * b = 1 + q ∧ s * b = b * t

def characterLaws (p s : Tab n n) : Prop :=
  p * p = 1 + s + p ∧ s * s = 1 ∧ s * p = p

theorem balance_flip {b : Tab n m} {p s : Tab n n} {q t : Tab m m}
    (h : balance b p q s t) (hs : sᵀ = s) (ht : tᵀ = t) :
    balance bᵀ q p t s := by
  have tr := congrArg Matrix.transpose h.2.2.symm
  rw [transpose_mul, transpose_mul, hs, ht] at tr
  simpa only [balance,transpose_transpose] using And.intro h.2.1 (And.intro h.1 tr)

theorem free_balance : balance freeRow coeff adjacent 1 1 := by
  unfold balance
  refine ⟨?_, ?_, by rw [Matrix.one_mul,Matrix.mul_one]⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem pairs_balance : balance pairs adjacent coeff 1 1 :=
  balance_flip free_balance transpose_one transpose_one

theorem fixed_balance : balance fixedRows long both flipLarge flipSmall := by
  unfold balance
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem triples_balance : balance triples both long flipSmall flipLarge :=
  balance_flip fixed_balance (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)

theorem fixed_laws : characterLaws long flipLarge := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem double_laws : characterLaws both flipSmall := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem adjacent_laws : characterLaws adjacent 1 := by
  refine ⟨?_,one_mul _,one_mul _⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem scalar_laws : characterLaws coeff 1 := by
  refine ⟨?_,one_mul _,one_mul _⟩
  ext i j
  fin_cases i
  fin_cases j
  decide

end QV.Trial
