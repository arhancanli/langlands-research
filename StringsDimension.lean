import StringsWeight
import Mathlib.Tactic.Ring

namespace QV.Strings
open Finset

variable {ι : Type*} (I : Finset ι) (d : ι → ℕ)

def descends : Prop := ∀ i ∈ I, 2 ≤ d i → ∃ j ∈ I, d j + 1 = d i

theorem no_gaps (step : descends I d) (i : ι) (hi : i ∈ I)
    (k : ℕ) (hk : k ≤ d i) (pos : 0 < k) : ∃ j ∈ I, d j = k := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨i,hi,rfl⟩
  | of_succ j _ ih =>
    obtain ⟨v,hv,hd⟩ := ih (by omega)
    obtain ⟨w,hw,he⟩ := step v hv (by omega)
    exact ⟨w,hw,by omega⟩

def cost (r : ℕ → ℕ) (m : ℕ) := ∑ j ∈ range m, (j+1) * r (j+1)

theorem capacity (step : descends I d) (i : ι) (hi : i ∈ I)
    (r : ℕ → ℕ) (rank : ι → ℕ) (lower : ∀ j ∈ I, r (d j) ≤ rank j) :
    cost r (d i) ≤ ∑ j ∈ I, d j * rank j := by
  classical
  have chooseAll : ∀ j : ℕ, ∃ v ∈ I, j < d i → d v = j + 1 := by
    intro j
    by_cases hj : j < d i
    · obtain ⟨v,hv,he⟩ := no_gaps I d step i hi (j+1) hj (by omega)
      exact ⟨v,hv,fun _ => he⟩
    · exact ⟨i,hi,fun h => (hj h).elim⟩
  let f := fun j => Classical.choose (chooseAll j)
  have hf : ∀ j, f j ∈ I ∧ (j < d i → d (f j) = j+1) :=
    fun j => Classical.choose_spec (chooseAll j)
  have hinj : Set.InjOn f ↑(range (d i)) := by
    intro x hx y hy e
    have h := (hf x).2 (mem_range.mp hx)
    rw [e, (hf y).2 (mem_range.mp hy)] at h
    omega
  have hsub : (range (d i)).image f ⊆ I := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (hf j).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun j => d j * rank j) (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hinj]
  unfold cost
  apply sum_le_sum
  intro j hj
  rw [← (hf j).2 (mem_range.mp hj)]
  exact Nat.mul_le_mul_left _ (lower _ (hf j).1)

def rankSp (j : ℕ) := 1 + j%2
def rankSO (j : ℕ) := 2 - j%2

theorem add_weight (r : ℕ → ℕ) (m : ℕ) :
    cost r (m+1) = cost r m + (m+1)*r (m+1) := sum_range_succ _ _

theorem symplectic_even (k : ℕ) : cost rankSp (2*k) = 3*k^2+k := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,add_weight,add_weight,ih,
      show rankSp (2*k+1+1) = 1 by unfold rankSp; omega,
      show rankSp (2*k+1) = 2 by unfold rankSp; omega]
    ring

theorem symplectic_odd (k : ℕ) : cost rankSp (2*k+1) = 3*k^2+5*k+2 := by
  rw [add_weight,symplectic_even,show rankSp (2*k+1) = 2 by unfold rankSp; omega]
  ring

theorem orthogonal_even (k : ℕ) : cost rankSO (2*k) = 3*k^2+2*k := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,add_weight,add_weight,ih,
      show rankSO (2*k+1+1) = 2 by unfold rankSO; omega,
      show rankSO (2*k+1) = 1 by unfold rankSO; omega]
    ring

theorem orthogonal_odd (k : ℕ) : cost rankSO (2*k+1) = 3*k^2+4*k+1 := by
  rw [add_weight,orthogonal_even,show rankSO (2*k+1) = 1 by unfold rankSO; omega]
  ring

theorem attain_cost (r : ℕ → ℕ) (m : ℕ) :
    descends (range m) (fun i => i+1) ∧
      (∑ j ∈ range m, (j+1)*r (j+1)) = cost r m := by
  refine ⟨?_,rfl⟩
  intro j hj hj2
  change 2 ≤ j+1 at hj2
  rw [mem_range] at hj
  exact ⟨j-1,mem_range.mpr (by omega), by change j-1+1+1 = j+1; omega⟩

end QV.Strings
