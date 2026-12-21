import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Cast.Basic

/-! Frobenius exponents are doubled. The first exponent and the two
endpoints of each string are enough for the length-two exclusion. -/
namespace QV.Occurs

def fits (s : ℤ) (r : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ r → -1 ≤ s + 2*i ∧ s + 2*i ≤ 1

theorem string_length {s : ℤ} {r : ℕ} (h : fits s r) : r ≤ 1 := by
  have := h 0 (Nat.zero_le _)
  have := h r le_rfl
  omega

theorem string_endpoints {s : ℤ} {r : ℕ} (h : fits s r) (hr : 0 < r) :
    r = 1 ∧ s = -1 ∧ s + 2*r = 1 := by
  have := h 0 (Nat.zero_le _)
  have := h r le_rfl
  omega

theorem no_center_in_pair {s : ℤ} {r : ℕ} (h : fits s r) (hr : 0 < r)
    (i : ℕ) : s + 2*i ≠ 0 := by
  have := string_endpoints h hr
  omega

theorem at_most_one_pair {ι α : Type*} {s : ι → ℤ} {r : ι → ℕ} (a : ι → α)
    (w : α) (h : ∀ i, fits (s i) (r i))
    (hw : ∀ i, s i = -1 → a i = w)
    (hm : ∀ i j, s i = -1 → s j = -1 → a i = a j → i = j)
    (i j : ι) (hi : 0 < r i) (hj : 0 < r j) : i = j := by
  have si := (string_endpoints (h i) hi).2.1
  have sj := (string_endpoints (h j) hj).2.1
  exact hm i j si sj ((hw i si).trans (hw j sj).symm)

end QV.Occurs
