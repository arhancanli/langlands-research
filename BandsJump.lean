import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.Bands

/-! The local permutation and the total trace of digits.
Use signed labels. After fixing the leading column, the translation
by local Frobenius acts on each column through one permutation. -/

inductive Slot where
  | lo | mid | hi
  deriving DecidableEq

def rev : Slot → Slot
  | .lo => .hi
  | .hi => .lo
  | .mid => .mid

theorem rev_sq (i : Slot) : rev (rev i) = i := by cases i <;> rfl

theorem fixed_iff (i : Slot) : rev i = i ↔ i = .mid := by
  cases i <;> decide

theorem commute_three (σ : Slot → Slot) (h : Function.Injective σ)
    (hc : ∀ i, σ (rev i) = rev (σ i)) : σ = id ∨ σ = rev := by
  have hm : σ .mid = .mid := (fixed_iff _).mp (hc .mid).symm
  have he : σ .hi = rev (σ .lo) := hc .lo
  cases e : σ .lo with
  | lo =>
    left
    rw [e] at he
    funext x
    cases x <;> first | exact e | exact hm | exact he
  | mid =>
    exact False.elim (by have := h (e.trans hm.symm); cases this)
  | hi =>
    right
    rw [e] at he
    funext x
    cases x <;> first | exact e | exact hm | exact he

theorem two_signs (σ : Bool → Bool) (h : Function.Injective σ) :
    σ = id ∨ σ = Bool.not := by
  cases a : σ false <;> cases b : σ true
  · exact False.elim (by have := h (a.trans b.symm); cases this)
  · left; funext x; cases x <;> assumption
  · right; funext x; cases x <;> assumption
  · exact False.elim (by have := h (a.trans b.symm); cases this)

variable {I : Type*}

theorem rows (d : I → ℕ → ℤ) (s : I → I)
    (h : ∀ i j, d (s i) j = d i (j+1)) (i : I) (j : ℕ) :
    d i j = d (s^[j] i) 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [← h, ih, Function.iterate_succ_apply]

theorem commute_of_rows (d : I → ℕ → ℤ) (s r : I → I)
    (h : ∀ i j, d (s i) j = d i (j+1)) (a : ∀ i j, d (r i) j = -d i j)
    (sep : Function.Injective fun i => d i 0) (i : I) :
    s (r i) = r (s i) := by
  apply sep
  simp only [h, a]

def val (p : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + p * val p as

theorem eval_injective (p : ℤ) (hp : 1 < p) (m : ℤ) (hm : 2*m < p)
    {a b : List ℤ} (ha : ∀ i ∈ a, -m ≤ i ∧ i ≤ m)
    (hb : ∀ i ∈ b, -m ≤ i ∧ i ≤ m) (hn : a.length = b.length)
    (he : val p a = val p b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons i l ih =>
    cases b with
    | nil => simp at hn
    | cons j r =>
      have hi := ha i (by simp)
      have hj := hb j (by simp)
      simp only [val] at he
      have h₁ : val p l = val p r := by
        rcases lt_trichotomy (val p l) (val p r) with e|e|e
        · have := mul_le_mul_of_nonneg_left (show val p l + 1 ≤ val p r by omega)
              (show 0 ≤ p by omega)
          rw [mul_add, mul_one] at this
          omega
        · exact e
        · have := mul_le_mul_of_nonneg_left (show val p r + 1 ≤ val p l by omega)
              (show 0 ≤ p by omega)
          rw [mul_add, mul_one] at this
          omega
      rw [h₁] at he
      have h₂ : i = j := by omega
      subst j
      exact congrArg (List.cons i) (ih (fun x hx => ha _ (by simp [hx]))
        (fun x hx => hb _ (by simp [hx])) (by simpa using hn) h₁)

end QV.Bands
