import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace QV.Every

variable {X I S : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
  [CommSemiring S]

def Carries (A : Matrix (X × I) (X × I) S) (σ : Equiv.Perm X) : Prop :=
  ∀ i j, i.1 ≠ σ j.1 → A i j = 0

omit [DecidableEq I] in
theorem carries_mul {A B : Matrix (X × I) (X × I) S}
    {σ τ : Equiv.Perm X} (ha : Carries A σ) (hb : Carries B τ) :
    Carries (A * B) (σ * τ) := by
  intro i j ne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k.1 = τ j.1
  · have h' : i.1 ≠ σ k.1 := by rw [h]; exact ne
    rw [ha i k h', zero_mul]
  · rw [hb k j h, mul_zero]

theorem carries_power {A : Matrix (X × I) (X × I) S}
    {σ : Equiv.Perm X} (h : Carries A σ) (k : ℕ) :
    Carries (A^k) (σ^k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    intro i j hne
    have he : i ≠ j := fun e => hne (congrArg Prod.fst e)
    exact Matrix.one_apply_ne he
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact carries_mul ih h

omit [DecidableEq I] in
theorem trace_fixed_blocks {A : Matrix (X × I) (X × I) S}
    {σ : Equiv.Perm X} (h : Carries A σ) :
    A.trace = ∑ x : X, if σ x = x then ∑ i : I, A (x,i) (x,i) else 0 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : σ x = x
  · rw [ite_eq_left hx]
    rfl
  rw [ite_eq_right hx]
  exact Finset.sum_eq_zero fun i _ => h (x,i) (x,i) (Ne.symm hx)

theorem derangement_power {A : Matrix (X × I) (X × I) S}
    {σ : Equiv.Perm X} (h : Carries A σ) (k : ℕ) (hσ : ∀ x, (σ^k) x ≠ x) :
    (A^k).trace = 0 := by
  rw [trace_fixed_blocks (carries_power h k)]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right (hσ x)

end QV.Every
