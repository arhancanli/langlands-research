import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Polar

open Finset
variable {I k : Type*} [Field k]

def ZeroMoments (s : Finset I) (z c : I → k) : Prop :=
  ∀ n : ℕ, n ≠ 0 → (∑ i ∈ s, c i * z i ^ n) = 0

theorem drop_root [DecidableEq I] {s : Finset I} {z c : I → k}
    (h : ZeroMoments s z c) (a : I) :
    ZeroMoments (s.erase a) z (fun i => c i * (z i - z a)) := by
  intro n hn
  let f := fun i => c i * (z i - z a) * z i ^ n
  have hz : f a = 0 := by simp [f]
  have rm : ∑ i ∈ s.erase a, f i = ∑ i ∈ s, f i := by
    by_cases ha : a ∈ s
    · simpa only [hz, add_zero] using sum_erase_add _ f ha
    · rw [erase_eq_of_notMem ha]
  have e : f = fun i => c i * z i ^ (n+1) - c i * z i ^ n * z a := by
    funext i
    unfold f
    ring
  change ∑ i ∈ s.erase a, f i = 0
  rw [rm, e, sum_sub_distrib, ← sum_mul, h n hn, h (n+1) (Nat.succ_ne_zero _)]
  ring

theorem weights_unique {s : Finset I} {z c : I → k} (hi : Function.Injective z)
    (hz : ∀ i ∈ s, z i ≠ 0) (h : ZeroMoments s z c) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c
  · rename_i s ih
    intro i hi'
    by_cases ha : ∃ a ∈ s, a ≠ i
    · obtain ⟨a,ha,hn⟩ := ha
      have main := ih _ (erase_ssubset ha) (fun j hj => hz j (mem_of_mem_erase hj))
        (drop_root h a) i (mem_erase.mpr ⟨Ne.symm hn, hi'⟩)
      exact (mul_eq_zero.mp main).resolve_right (sub_ne_zero.mpr (hi.ne (Ne.symm hn)))
    · have eq : s = {i} := by
        ext a
        rw [mem_singleton]
        exact ⟨fun hm => Classical.byContradiction fun hn => ha ⟨a,hm,hn⟩, fun he => he.symm ▸ hi'⟩
      have u := h 1 one_ne_zero
      rw [eq, sum_singleton, pow_one] at u
      exact (mul_eq_zero.mp u).resolve_right (hz i hi')

theorem recover_degree {s : Finset I} {z c d : I → k} (degree : I → ℕ)
    (hi : Function.Injective z) (hz : ∀ i ∈ s, z i ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → (∑ i ∈ s, c i * z i ^ n) = ∑ i ∈ s, d i * z i ^ n)
    (j m : ℕ) :
    (∑ i ∈ s with degree i = j, c i * z i ^ m) =
    ∑ i ∈ s with degree i = j, d i * z i ^ m := by
  have eq : ZeroMoments s z (fun i => c i - d i) := by
    intro n hn
    simp only [sub_mul, sum_sub_distrib, h n hn, sub_self]
  refine sum_congr rfl fun i hm => ?_
  rw [sub_eq_zero.mp (weights_unique hi hz eq i (mem_filter.mp hm).1)]

end QV.Polar
