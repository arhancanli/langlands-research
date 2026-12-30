import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic

noncomputable section
namespace QV.Weights

open Finset
variable {n : ℕ}

/-- A bound for both the deep output and contraction of the lower factor.
    The input bound is the common denominator of the inverse entries. -/
theorem lower_contraction {m a b d e v : ℤ} (ha : m + 2 ≤ a - b)
    (hd : 0 ≤ d) (he : e ≤ m) (hv : -m ≤ v) :
    2 ≤ a + d - (b + e) ∧ 1 ≤ a - b + v := by
  omega

def stair (n : ℕ) (i : Fin n) : ℤ := n - 1 - (i.val : ℤ)

theorem chamber_bound (i j : Fin n) (hij : i < j)
    (d : Fin n → ℤ) (hd : ∀ s, 0 ≤ d s ∧ d s ≤ 2 * ((n : ℤ) - 1))
    (v : ℤ) (hv : -(2 * ((n : ℤ) - 1)) ≤ v) :
    2 ≤ 2 * (n : ℤ) * stair n i + d i - (2 * n * stair n j + d j) ∧
    1 ≤ 2 * (n : ℤ) * stair n i - 2 * n * stair n j + v := by
  refine lower_contraction ?_ (hd i).1 (hd j).2 hv
  have h : 1 ≤ stair n i - stair n j := by unfold stair; omega
  have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (n : ℤ) by omega)
  rw [mul_sub, mul_one] at this
  omega

theorem adjacent_left_descent (w : Equiv.Perm (Fin (n+1))) (hw : w ≠ 1) :
    ∃ i : Fin n, w.symm i.succ < w.symm i.castSucc := by
  by_contra! h
  have hs : StrictMono w.symm := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact lt_of_le_of_ne (h i) (fun e => Fin.castSucc_lt_succ.ne (w.symm.injective e))
  have he := hs.eq_id
  apply hw
  apply Equiv.ext
  intro i
  have hi : w.symm i = i := congrFun he i
  exact (congrArg w hi).symm.trans (w.apply_symm_apply i)

variable {κ R : Type*} [Fintype κ] [Ring R]

/-- The nonidentity cell has one exceptional term and a constant family
    indexed by the residue field. -/
theorem panel_cancel (hchar : (Fintype.card κ : R) = 0)
    {x y : R} (f : κ → R) (hc : ∀ u, f u = y)
    (h : x + ∑ u, f u = 0) : x = 0 := by
  simpa [hc, nsmul_eq_mul, hchar] using h

theorem panel_support (hchar : (Fintype.card κ : R) = 0)
    (h : Equiv.Perm (Fin (n+1)) → R)
    (f : Fin n → Equiv.Perm (Fin (n+1)) → κ → R)
    (hzero : ∀ i w, h w + ∑ u, f i w u = 0)
    (heq : ∀ i (w : Equiv.Perm (Fin (n+1))), w.symm i.succ < w.symm i.castSucc →
      ∃ c, ∀ u, f i w u = c)
    (w : Equiv.Perm (Fin (n+1))) (hw : w ≠ 1) : h w = 0 := by
  obtain ⟨i, hi⟩ := adjacent_left_descent w hw
  obtain ⟨_, hc⟩ := heq i w hi
  exact panel_cancel hchar (f i w) hc (hzero i w)

theorem panel_initial (hchar : (Fintype.card κ : R) = 0) (v : R) :
    (∑ _ : κ, v) = 0 := by
  simp [nsmul_eq_mul, hchar]

/-- The loss of up to two in each simple gap when expanding a product
    of distinct adjacent factors. -/
theorem product_gap (a b l c r : ℤ) (hab : 2 ≤ a - b)
    (hl : 0 ≤ l) (hc : c ≤ 1) (hr : 0 ≤ r) :
    b + c - r ≤ a + l - c := by
  omega

end QV.Weights
