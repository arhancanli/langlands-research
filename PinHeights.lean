import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Principal

/-- A prime-to-p index cannot equal a strictly later Frobenius multiple. -/
theorem distinct_powers {p a b m n : ℕ} (hp : p.Prime)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (he : a * p^m = b * p^n) : a=b ∧ m=n := by
  have haux : ∀ {x y r s : ℕ}, (¬p ∣ y) → x * p^r = y * p^s → r ≤ s := by
    intro x y r s hy h
    by_contra! hlt
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hc, pow_succ, pow_add] at h
    have h0 : y = x*p^c*p := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos)
      rw [← h]
      ring
    exact hy (h0.symm ▸ dvd_mul_left _ _)
  have h := Nat.le_antisymm (haux hb he) (haux ha he.symm)
  subst n
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) he,rfl⟩

theorem earlier_index_dvd {p i j r : ℕ} (hp : p.Prime) (hi : ¬p ∣ i)
    (h : i ∣ j * p^r) : i ∣ j :=
  (hp.coprime_pow_of_not_dvd hi).dvd_of_dvd_mul_right h

theorem divide_to_align {i j : ℕ} (h : i ∣ j) :
    (j/i) * i = j ∧ (i<j → 2 ≤ j/i) := by
  have e := Nat.div_mul_cancel h
  refine ⟨e,?_⟩
  intro hij
  by_contra! ht
  have hle := Nat.mul_le_mul_right i (show j/i ≤ 1 by omega)
  rw [e,one_mul] at hle
  omega

/-- Successive doublings first enter (n, 2n] at a unique time. -/
theorem first_exit {a n : ℕ} (ha : 0<a) (hb : a ≤ n) :
    ∃ r : ℕ, 0<r ∧ n < a * 2^r ∧ a * 2^r ≤ 2*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < a*2
    · exact ⟨1,by decide,by simpa using h,by simp;omega⟩
    obtain ⟨r,hr,hl,hu⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨r+1,by omega,?_,?_⟩ <;> rw [pow_succ,←mul_assoc] <;> omega

theorem unique_exit {a n m r : ℕ} (hm : n < a * 2^m) (hr : a * 2^r ≤ 2*n) :
    r ≤ m := by
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show m+1 ≤ r from h)
  have hmul := Nat.mul_le_mul_left a hpow
  rw [pow_succ, ←mul_assoc] at hmul
  omega

end QV.Principal
