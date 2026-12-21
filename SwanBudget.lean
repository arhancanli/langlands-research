import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Counting irreducible summands with two nonnegative weights.
The first weight is dimension, the second Swan conductor. -/

namespace QV.Swan
open Multiset

variable {α : Type*} (d b : α → ℕ)

def total (b : α → ℕ) (S : Multiset α) : ℕ := (S.map b).sum

theorem cost_le {x : α} {S : Multiset α} (hx : x ∈ S) : b x ≤ total b S :=
  Multiset.le_sum_of_mem <| Multiset.mem_map.mpr ⟨x,hx,rfl⟩

theorem large_part {S : Multiset α} {n : ℕ} (h : total d S ≤ n)
    (hl : ∀ x ∈ S, ¬ d x ≤ n/2) :
    S = 0 ∨ ∃ x, S = {x} ∧ n/2 < d x := by
  induction S using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons x S _ =>
    have hx := hl x (mem_cons_self x S)
    have hs : S = 0 := by
      by_contra hn
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hn
      have hxy := hl y (mem_cons_of_mem hy)
      have hy' := cost_le d hy
      change total d (x ::ₘ S) ≤ n at h
      simp only [total, map_cons, sum_cons] at h hy'
      omega
    exact .inr ⟨x, by simp [hs], by omega⟩

variable [DecidableEq α]

theorem small_match {S T : Multiset α} {n B : ℕ}
    (hs : total b S ≤ B) (ht : total b T ≤ B)
    (htest : ∀ x, d x ≤ n/2 → b x ≤ B → count x S = count x T) :
    S.filter (fun x => d x ≤ n/2) = T.filter (fun x => d x ≤ n/2) := by
  apply Multiset.ext.mpr
  intro x
  rw [count_filter, count_filter]
  split
  · rename_i hx
    by_cases hb : b x ≤ B
    · exact htest x hx hb
    have hxs : x ∉ S := fun h => hb ((cost_le b h).trans hs)
    have hxt : x ∉ T := fun h => hb ((cost_le b h).trans ht)
    simp [hxs,hxt]
  · rfl

theorem common_removal {S T : Multiset α} {n B : ℕ}
    (hs : total d S = n) (ht : total d T = n)
    (hbs : total b S = B) (hbt : total b T = B)
    (htest : ∀ x, d x ≤ n/2 → b x ≤ B → count x S = count x T) :
    S = T ∨ ∃ C : Multiset α, ∃ x y, S = C + {x} ∧ T = C + {y} ∧
      n/2 < d x ∧ d x = d y ∧ b x = b y ∧ b x ≤ B := by
  let p := fun x => d x ≤ n/2
  let C := S.filter p
  let U := S.filter fun x => ¬ p x
  let V := T.filter fun x => ¬ p x
  have e : C = T.filter p := small_match d b hbs.le hbt.le htest
  have eu : C + U = S := filter_add_not p S
  have ev : C + V = T := by rw [e]; exact filter_add_not p T
  rw [← eu] at hs hbs
  rw [← ev] at ht hbt
  simp only [total, map_add, sum_add] at hs ht hbs hbt
  have hu : total d U ≤ n := by unfold total; omega
  have hv : total d V ≤ n := by unfold total; omega
  have leU : ∀ x ∈ U, ¬ d x ≤ n/2 := fun _ hx => (mem_filter.mp hx).2
  have leV : ∀ x ∈ V, ¬ d x ≤ n/2 := fun _ hx => (mem_filter.mp hx).2
  rcases large_part d hu leU with zu | ⟨x,hx,hx'⟩ <;>
    rcases large_part d hv leV with zv | ⟨y,hy,hy'⟩
  · left; rw [← eu, ← ev, zu, zv]
  · simp [zu,hy] at hs ht; omega
  · simp [hx,zv] at hs ht; omega
  · right
    rw [hx] at eu
    rw [hy] at ev
    simp [hx,hy] at hs ht hbs hbt
    exact ⟨C,x,y,eu.symm,ev.symm,hx',by omega,by omega,by omega⟩

theorem high_break {d m t u : ℕ} (hd : 0 < d) (hm : 2*m ≤ d) (hu : t < u) :
    2*m*t < d*u := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_right t hm) (Nat.mul_lt_mul_of_pos_left hu hd)

theorem needed_budget {d m t u B : ℕ} (hd : 0 < d) (hm : 2*m ≤ d)
    (ht : t ≤ B) (hu : ¬ 2*m*t < d*u) : u ≤ B := by
  by_contra h
  exact hu (high_break hd hm (by omega))

theorem calibrate {d t B : ℕ} (hd : 3 ≤ d) (ht : t ≤ B) (hb : 0 < B) :
    2 * 1 * t < d * B := by
  have := Nat.mul_le_mul_right B hd
  omega

end QV.Swan
