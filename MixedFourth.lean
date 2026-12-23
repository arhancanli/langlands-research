import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Mixed

open Finset

variable {R : Type*} [CommRing R] (E : R →+ ℝ)

theorem step_two (x z : R) (m : ℝ) (hz : E (z^2) ≤ m)
    (h : E (x*z)=0) : E ((x+z)^2) ≤ E (x^2)+m := by
  rw [show (x+z)^2=x^2+z^2+(x*z+x*z) by ring]
  rw [map_add,map_add,map_add,h]
  linarith

/-- Only the mixed moments through degree four are needed. -/
theorem step_four (x z : R) (m : ℝ) (hz : E (z^4) ≤ m)
    (h1 : E (x^3*z)=0) (h2 : E (x^2*z^2)=E (x^2)*E (z^2))
    (h3 : E (x*z^3)=0) :
    E ((x+z)^4) ≤ E (x^4)+6*E (x^2)*E (z^2)+m := by
  rw [show (x+z)^4=x^4+z^4+(4:ℕ) • (x^3*z)+(6:ℕ) • (x^2*z^2)+(4:ℕ) • (x*z^3)
    by simp only [nsmul_eq_mul]; norm_num; ring]
  simp only [map_add,map_nsmul,h1,h2,h3]
  norm_num [nsmul_eq_mul]
  linarith

theorem budget_step (x z : R) (s m : ℝ)
    (hx : E x = 0 ∧ E (x^2) ≤ s ∧ E (x^4) ≤ s+3*s^2)
    (hz : E z = 0 ∧ 0 ≤ E (z^2) ∧ E (z^2) ≤ m ∧ E (z^4) ≤ m)
    (hs : 0 ≤ s)
    (h : E (x*z)=0) (h1 : E (x^3*z)=0)
    (h2 : E (x^2*z^2)=E (x^2)*E (z^2)) (h3 : E (x*z^3)=0) :
    E (x+z) = 0 ∧ E ((x+z)^2) ≤ s+m ∧ E ((x+z)^4) ≤ s+m+3*(s+m)^2 := by
  obtain ⟨h0,hx2,hx4⟩ := hx
  obtain ⟨hg,hp,hz2,hz4⟩ := hz
  refine ⟨by rw [map_add,h0,hg,zero_add],(step_two E x z m hz2 h).trans
    (by linarith),?_⟩
  have hmul := mul_le_mul hx2 hz2 hp hs
  have hfour := step_four E x z m hz4 h1 h2 h3
  nlinarith only [hmul,hfour,hx4,sq_nonneg m]

variable {ι : Type*} [DecidableEq ι]

theorem fourth_sum (z : ι → R) (m : ι → ℝ)
    (hz : ∀ i, E (z i)=0 ∧ 0 ≤ E ((z i)^2) ∧ E ((z i)^2) ≤ m i ∧ E ((z i)^4) ≤ m i)
    (indep : ∀ i (t : Finset ι), i ∉ t →
      let x := ∑ j ∈ t, z j
      E (x*z i)=0 ∧ E (x^3*z i)=0 ∧
      E (x^2*(z i)^2)=E (x^2)*E ((z i)^2) ∧ E (x*(z i)^3)=0)
    (s : Finset ι) :
    let x := ∑ i ∈ s, z i
    let b := ∑ i ∈ s, m i
    E x = 0 ∧ E (x^2) ≤ b ∧ E (x^4) ≤ b+3*b^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨h,h1,h2,h3⟩ := indep i t hi
    dsimp
    rw [sum_insert hi,sum_insert hi,add_comm (z i),add_comm (m i)]
    apply budget_step E _ _ _ _ ih (hz i) _ h h1 h2 h3
    exact sum_nonneg fun j _ => (hz j).2.1.trans (hz j).2.2.1

end QV.Mixed
