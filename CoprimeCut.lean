import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Coprime

open Finset
variable {I J L : Type*}

def cost (x : I → ℚ) (y : J → ℚ) (s : Finset (I × J)) :=
  ∑ e ∈ s, (x e.1 + y e.2)

def row [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : Finset (I × J)) (i : I) := univ.filter (fun j => (i,j) ∈ s)

def col [Fintype I] [DecidableEq I] [DecidableEq J]
    (s : Finset (I × J)) (j : J) := univ.filter (fun i => (i,j) ∈ s)

/-- Multiply the difference from the average by the number of labels. -/
def defect [Fintype L] (x : I → ℚ) (h : L → I → ℚ) (s : Finset I) : ℚ :=
  (Fintype.card L : ℚ) * (∑ i ∈ s, x i) - ∑ a, ∑ i ∈ s, h a i

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem cost_split (x : I → ℚ) (y : J → ℚ) (s : Finset (I × J)) :
    cost x y s = (∑ j, ∑ i ∈ col s j, x i) + (∑ i, ∑ j ∈ row s i, y j) := by
  rw [cost, sum_add_distrib]
  congr 1
  · rw [← sum_ite_mem_eq s (fun e => x e.1), Fintype.sum_prod_type_right]
    simp only [col,sum_filter]
  · rw [← sum_ite_mem_eq s (fun e => y e.2), Fintype.sum_prod_type]
    simp only [row,sum_filter]

variable [Fintype L]

/-- Exact defect identity for an arbitrary set of cells. The final
term measures the excess over the individual labelled minima. -/
theorem decompose (x : I → ℚ) (y : J → ℚ) (h : L → I → ℚ) (b : L → J → ℚ)
    (s : Finset (I × J)) (H : L → ℚ) :
    (Fintype.card L : ℚ) * cost x y s - ∑ a, H a =
      (∑ j, defect x h (col s j)) + (∑ i, defect y b (row s i)) +
        ∑ a, (cost (h a) (b a) s - H a) := by
  simp only [defect,cost_split,sum_sub_distrib,sum_add_distrib,mul_add,← mul_sum]
  rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset L)) (f :=
        fun j a => ∑ i ∈ col s j, h a i),
      sum_comm (s := (univ : Finset I)) (t := (univ : Finset L)) (f :=
        fun i a => ∑ j ∈ row s i, b a j)]
  linarith

end QV.Coprime
