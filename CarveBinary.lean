import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Ring.Int.Defs

noncomputable section
namespace QV.Carve

/-! The shifts (2*d*j+b) carry the pair {0,d} to the lower half
of an interval. Reflection supplies exactly its upper half. -/
variable {e t j j' b b' r r' : ℕ}

def slot (d j b r : ℕ) : ℕ := 2*d*j + (b + r*d)

theorem within {d : ℕ} (hb : b < d) (hr : r < 2) : b + r*d < 2*d := by
  interval_cases r <;> omega

theorem tile_range {d : ℕ} (hj : j < t) (hb : b < d) (hr : r < 2) :
    slot d j b r < 2 * (d * t) := by
  have h := Nat.mul_le_mul_left (2*d) hj
  rw [Nat.mul_succ] at h
  rw [← mul_assoc]
  unfold slot
  have h₁ := within hb hr
  omega

theorem tile_disjoint {d : ℕ} (hb : b < d) (hr : r < 2)
    (hb' : b' < d) (hr' : r' < 2) (eq : slot d j b r = slot d j' b' r') :
    j = j' ∧ b = b' ∧ r = r' := by
  have h := within hb hr
  have h' := within hb' hr'
  unfold slot at eq
  have ej : j = j' := by
    rcases lt_trichotomy j j' with a|a|a
    · have ht := Nat.mul_le_mul_left (2*d) a
      rw [Nat.mul_succ] at ht
      omega
    · exact a
    · have ht := Nat.mul_le_mul_left (2*d) a
      rw [Nat.mul_succ] at ht
      omega
  subst j'
  interval_cases r <;> interval_cases r' <;> simp at eq ⊢ <;> omega

theorem tile_onto {d x : ℕ} (hd : 0 < d) (hx : x < 2*(d*t)) :
    ∃ j b r, j < t ∧ b < d ∧ r < 2 ∧ x = slot d j b r := by
  have h : 0 < 2*d := by omega
  have ht : x / (2*d) < t := (Nat.div_lt_iff_lt_mul h).mpr (by
    rw [mul_comm t, mul_assoc]; exact hx)
  have hm := Nat.mod_lt x h
  have eq := Nat.mod_add_div x (2*d)
  by_cases hb : x % (2*d) < d
  · exact ⟨_,_,0,ht,hb,by decide,by unfold slot; omega⟩
  · exact ⟨_,x % (2*d) - d,1,ht,by omega,by decide,by unfold slot; simp; omega⟩

theorem reflection {x : ℕ} (hx : x < 4*e) :
    (x < 2*e ∧ ¬ 4*e - 1 - x < 2*e) ∨
    (¬ x < 2*e ∧ 4*e - 1 - x < 2*e) := by omega

theorem paired_shift (a h l w m : ℤ) (eq : a + h = w) :
    (a + l) + (h + (m-1-w-l)) = m - 1 := by omega

end QV.Carve
