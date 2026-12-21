import PureDivision
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A scalar version of the averaging calculation on a linear orbit. -/
namespace QV.Pure
open Finset
variable {k G : Type*} [Field k] [Fintype G] [DecidableEq k]

def separate (s : Finset k) (a : k) := ∏ b ∈ s, (a-b)

omit [DecidableEq k] in
theorem separate_at {s : Finset k} {a : k} (ha : a ∈ s) :
    separate s a = 0 :=
  prod_eq_zero ha (sub_self _)

theorem at_top (s : Finset k) (a : k) :
    separate (s.erase a) a ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (mem_erase.mp hb).1.symm

theorem select_stabilizer (l : G → k) (a : k) (v : G → k) :
    (∑ g, separate ((univ.image l).erase a) (l g) * v g) =
    separate ((univ.image l).erase a) a * ∑ g ∈ univ.filter (fun i => l i = a), v g := by
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : l i = a
  · simp [h]
  · have hmem : l i ∈ ((univ.image l).erase a) :=
      mem_erase.mpr ⟨h,mem_image_of_mem l hi⟩
    rw [separate_at hmem, ite_eq_right h,zero_mul,mul_zero]

theorem not_zero_test (l : G → k) (a : k) (v : G → k) :
    (∑ g, separate ((univ.image l).erase a) (l g) * v g) = 0 ↔
      (∑ g ∈ univ.filter (fun i => l i = a), v g) = 0 := by
  rw [select_stabilizer,mul_eq_zero,or_iff_right (at_top _ _)]

end QV.Pure
