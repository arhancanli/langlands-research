import CoprimeErase
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Coprime
open Finset

variable {m n : ℕ} {B : ℚ}

def shifts (m : ℕ) (B : ℚ) (j : Fin m) : ℚ := (2 * (j.val : ℚ) + 1 - m) * B

theorem shifts_increase (hB : 0 < B) : StrictMono (shifts m B) := by
  intro i j h
  have e : (i.val : ℚ) < j.val := by exact_mod_cast h
  exact mul_lt_mul_of_pos_right (by linarith) hB

theorem shifts_zero (m : ℕ) (B : ℚ) : ∑ j, shifts m B j = 0 := by
  have e (i : Fin m) : shifts m B (Fin.revPerm i) = - shifts m B i := by
    have hi : i.val + 1 ≤ m := i.isLt
    rw [shifts, shifts, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub hi, Nat.cast_add,
      Nat.cast_one]
    ring
  have h := Equiv.sum_comp Fin.revPerm (shifts m B)
  simp_rw [e, sum_neg_distrib] at h
  linarith

theorem negative_prefix (hB : 0 < B) (s : Finset (Fin m)) (lo : lower s)
    (hne : s ≠ ∅) (ht : s ≠ univ) : ∑ j ∈ s, shifts m B j < 0 := by
  by_cases neg : ∀ j ∈ s, shifts m B j < 0
  · exact sum_neg neg (nonempty_iff_ne_empty.mpr hne)
  push Not at neg
  obtain ⟨i,hi,nonneg⟩ := neg
  have positive (j : Fin m) (hj : j ∈ sᶜ) : 0 < shifts m B j := by
    have le : i < j := lt_of_not_ge fun e => (mem_compl.mp hj) (lo i hi j e)
    exact nonneg.trans_lt (shifts_increase hB le)
  have nc : sᶜ.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using ht)
  have eq := sum_add_sum_compl s (shifts m B)
  rw [shifts_zero] at eq
  linarith [sum_pos positive nc]

variable {L : Type*} [Fintype L] [Nonempty L]

theorem balanced_defect (hB : 0 < B) (s : Finset (Fin m)) (lo : lower s) :
    0 ≤ defect (fun _ => 0) (fun _ : L => shifts m B) s ∧
      (defect (fun _ => 0) (fun _ : L => shifts m B) s = 0 ↔ s = ∅ ∨ s = univ) := by
  by_cases h : s = ∅ ∨ s = univ
  · rcases h with rfl|rfl <;> simp [defect, shifts_zero]
  push Not at h
  have w : (∑ l : L, ∑ i ∈ s, shifts m B i) < 0 :=
    sum_neg (fun _ _ => negative_prefix hB s lo h.1.ne_empty h.2) univ_nonempty
  have a : 0 < defect (fun _ => 0) (fun _ : L => shifts m B) s := by
    unfold defect
    simpa using w
  exact ⟨a.le,iff_of_false a.ne' (not_or.mpr ⟨h.1.ne_empty,h.2⟩)⟩

theorem balanced_erasure {x : Fin n → ℚ} {h : L → Fin n → ℚ} (hx : Monotone x)
    (vx : ∀ t, lower t → 0 ≤ defect x h t)
    (hm : 2 ≤ m) (hB : 0 < B) (l : L)
    (wide : ∀ i i', h l i' - h l i < 2 * B) (d : ℕ) (pos : 0 < d) (lt : d < n*m) :
    ∑ a, ordinate (h a) (shifts m B) d lt.le <
      (Fintype.card L : ℚ) * ordinate x (fun _ : Fin m => 0) d lt.le := by
  apply erase_all (b := fun _ : L => shifts m B) hx monotone_const vx
    (fun t ht => (balanced_defect (L := L) hB t ht).1)
    (fun t ht => (balanced_defect (L := L) hB t ht).2)
    l ⟨1,hm⟩ ⟨0,by omega⟩ _ d pos lt
  intro i j
  simp only [shifts,Nat.cast_one,Nat.cast_zero]
  linarith [wide i j]

end QV.Coprime
