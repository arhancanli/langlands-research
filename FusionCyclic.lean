import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Units.Basic

noncomputable section
namespace QV.Fusion

/- The modified cyclic block, over any coefficient ring including
dual numbers. Put the exceptional coordinate t e₁ first and list
the other basis vectors in reverse order. -/
variable {R : Type*} [CommRing R] {n : ℕ}

def chain (b : R) (x : Fin (n+2) → R) (i : Fin (n+1)) : R :=
  if i = 0 then b * x i.succ else x i.succ

theorem chain_first (b : R) (x : Fin (n+2) → R) :
    chain b x 0 = b * x (Fin.succ 0) := ite_eq_left rfl

theorem chain_kernel (b : Rˣ) {x : Fin (n+2) → R} (h : chain (b : R) x = 0)
    (i : Fin (n+1)) : x i.succ = 0 := by
  have e : chain (b : R) x i = 0 := congrFun h i
  by_cases hi : i = 0
  · rw [chain,ite_eq_left hi] at e
    calc
      _ = ↑(b⁻¹) * ((b : R) * x i.succ) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = 0 := by rw [e,mul_zero]
  · rw [chain,ite_eq_right hi] at e
    exact e

theorem fixed_eigenline (b : Rˣ) {x y : Fin (n+2) → R}
    (hx : chain (b : R) x = 0) (hy : chain (b : R) y = 0)
    (h0 : x 0 = y 0) : x = y := by
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  rw [chain_kernel b hx,chain_kernel b hy]

theorem line_obstruction [Nontrivial R] :
    ∃ x y : Fin (n+2) → R, chain 0 x = 0 ∧ chain 0 y = 0 ∧ x 0 = y 0 ∧ x ≠ y := by
  let x : Fin (n+2) → R := Fin.cases 1 (fun _ => 0)
  let y : Fin (n+2) → R := Fin.cases 1 (fun i => if i = 0 then 1 else 0)
  refine ⟨x,y,?_,?_,rfl,?_⟩
  · funext i
    simp [chain,x]
  · funext i
    by_cases h : i = 0 <;> simp [chain,y,h]
  · intro he
    have := congrFun he (Fin.succ 0)
    change (0 : R) = (if (0 : Fin (n+1)) = 0 then 1 else 0) at this
    simp at this

/- First derivative of the first elementary symmetric coordinate. -/
theorem ordered_motion {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (c : R) (hc : c ≠ 0) :
    c * ∑ i : ι, (if i = j then (1 : R) else 0) ≠ 0 := by
  simpa using hc

theorem diagonal_loss {p : ℕ} [CharP R p] (c : R) :
    c * ∑ _i : Fin p, (1 : R) = 0 := by simp

end QV.Fusion
