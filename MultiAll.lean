import MultiBoxes
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Every requested count in the full interval in the same dimension. -/
namespace QV.Multiplicities
open Matrix

def twoBox (x : Bit) : Matrix (Fin 2) (Fin 2) Bit := !![1,x; 0,1]

def fourBox (x : Bit × Bit × Bit) : Matrix (Fin 2) (Fin 2) Bit :=
  !![1,x.1; x.2.1,x.2.2]

theorem size_two : realizes 2 2 := by
  refine ⟨Fin 2,Bit,inferInstance,inferInstance,inferInstance,inferInstance,twoBox,
    Fintype.card_fin _,⟨?_,?_⟩,?_⟩
  · intro x y e
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) Bit => M 0 1) e
  · intro s x y
    refine ⟨if s 0 1 then x else y,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [twoBox]
  · rw [bit_sum]
    simp only [twoBox,det_fin_two]
    rfl

theorem size_four : realizes 2 4 := by
  refine ⟨Fin 2,Bit × Bit × Bit,inferInstance,inferInstance,inferInstance,
    inferInstance,fourBox,Fintype.card_fin _,⟨?_,?_⟩,?_⟩
  · intro x y e
    have h (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) Bit => M i j) e
    exact Prod.ext (h 0 1) (Prod.ext (h 1 0) (h 1 1))
  · intro s x y
    refine ⟨(if s 0 1 then x.1 else y.1,
      if s 1 0 then x.2.1 else y.2.1, if s 1 1 then x.2.2 else y.2.2),?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fourBox]
  · simp only [Fintype.sum_prod_type,bit_sum,fourBox,det_fin_two]
    rfl

theorem realize_every (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (hu : t ≤ 2^k) :
    realizes k t := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    have e : (t < 2^(1+1) ∧ t % 2 = 1) ∨ t = 2 ∨ t = 4 := by norm_num at *; omega
    rcases e with h | rfl | rfl
    · exact realize_odd 1 t h.1 h.2
    · exact size_two
    · exact size_four
  | succ k hk ih =>
    rw [pow_succ] at hu
    by_cases ho : t % 2 = 1
    · exact realize_odd k t (by rw [pow_succ]; omega) ho
    · have e : t = (t/2)*2 := by omega
      exact e.symm ▸ double_size (by omega) (ih (t/2) (by omega) (by omega))

end QV.Multiplicities
