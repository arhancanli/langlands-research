import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

noncomputable section
namespace QV.Angle

open Finset

variable {I : Type*} [Fintype I]

def len (a : I → ℤ) := ∑ i, (a i)^2

theorem same_length (a : I → ℤ) (e : Equiv.Perm I) :
    len (fun i => a (e i)) = len a :=
  Equiv.sum_comp e (fun i => (a i)^2)

theorem deficit (a b c : I → ℤ) (h : ∀ i, a i + b i = 2*c i) :
    ∑ i, (a i-b i)^2 = 2*len a + 2*len b - 4*len c := by
  unfold len
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  nlinarith only [congrArg (fun z : ℤ => z^2) (h i)]

theorem midpoint (a b c : I → ℤ) (hab : len a = len b) (hac : len a = len c)
    (h : ∀ i, a i + b i = 2*c i) : a=c ∧ b=c := by
  have he : ∑ i, (a i-b i)^2 = 0 := by
    rw [deficit a b c h,← hab,← hac]
    ring
  have hz (i : I) : a i = b i := by
    have aux := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j-b j))).mp he i
      (mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp aux)
  constructor <;> funext i <;> have := h i <;> specialize hz i <;> omega

theorem orbit_midpoint (a : I → ℤ) (i j k : Equiv.Perm I)
    (h : ∀ t, a (j t)+a (k t)=2*a (i t)) :
    ∀ t, a (j t)=a (i t) ∧ a (k t)=a (i t) := by
  have hh := midpoint _ _ _ ((same_length a j).trans (same_length a k).symm)
    ((same_length a j).trans (same_length a i).symm) h
  exact fun t => ⟨congrFun hh.1 t,congrFun hh.2 t⟩

/-- Twist-duality for the two ordered plane jumps gives the midpoint
equation and equal lists as soon as the determinant jumps agree. -/
theorem plane_match (u v x y d : ℤ) (hl : u=d-y) (hr : v=d-x) :
    (u+v)+(x+y)=2*d ∧ (u+v=d → u=x ∧ v=y) := by omega

end QV.Angle
