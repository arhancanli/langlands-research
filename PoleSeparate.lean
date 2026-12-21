import PoleRows
import Mathlib.Tactic.LinearCombination

/-! Two phase choices separate the four signs. Two numerators then
separate the row from the column. -/
noncomputable section
open QV.Moment
namespace QV.Pole

def eqn (L : ℝ) (ε : ℂ) (c : ℤ → ℂ) :=
  (Summable fun k => ‖c k‖) ∧ RowVanish L ε c

def quad (δ : ℂ) (a b u v x y : ℂ) :=
   (a*u + b*v) + δ*(a*x + b*y)

theorem solve_two {a b u v : ℂ} (h : a^2 ≠ b^2)
    (he : a*u+b*v = 0) (hf : b*u+a*v = 0) : u=0 ∧ v=0 := by
  have hn : a^2-b^2 ≠ 0 := sub_ne_zero.mpr h
  constructor
  · apply (mul_eq_zero.mp (show (a^2-b^2)*u=0 by linear_combination a*he-b*hf)).resolve_left hn
  · apply (mul_eq_zero.mp (show (a^2-b^2)*v=0 by linear_combination a*hf-b*he)).resolve_left hn

theorem solve_four {a b u v x y : ℂ} (h : a^2 ≠ b^2)
    (he : quad 1 a b u v x y = 0) (hf : quad 1 b a u v x y = 0)
    (hg : quad (-1) a b u v x y = 0) (hh : quad (-1) b a u v x y = 0) :
    u=0 ∧ v=0 ∧ x=0 ∧ y=0 := by
  unfold quad at *
  obtain ⟨hu,hv⟩ := solve_two (u:=u) (v:=v) h
    (by linear_combination he/2+hg/2) (by linear_combination hf/2+hh/2)
  obtain ⟨hx,hy⟩ := solve_two (u:=x) (v:=y) h
    (by linear_combination he/2-hg/2) (by linear_combination hf/2-hh/2)
  exact ⟨hu,hv,hx,hy⟩

def signs (L : ℝ) (a b u v x y : ℤ → ℂ) :=
  eqn L (-1) (fun r => quad 1 (a r) (b r) (u r) (v r) (x r) (y r)) ∧
  eqn L (-1) (fun r => quad 1 (b r) (a r) (u r) (v r) (x r) (y r)) ∧
  eqn L 1 (fun r => quad (-1) (a r) (b r) (u r) (v r) (x r) (y r)) ∧
  eqn L 1 (fun r => quad (-1) (b r) (a r) (u r) (v r) (x r) (y r))

theorem signs_zero {L : ℝ} (hL : 0 < L) {a b u v x y : ℤ → ℂ}
    (h : signs L a b u v x y) (r : ℤ) (hr : (a r)^2 ≠ (b r)^2) :
    u r=0 ∧ v r=0 ∧ x r=0 ∧ y r=0 := by
  obtain ⟨he,hf,hg,hh⟩ := h
  exact solve_four hr (row_unique hL (by simp) he.1 he.2 r)
    (row_unique hL (by simp) hf.1 hf.2 r)
    (row_unique hL (by simp) hg.1 hg.2 r)
    (row_unique hL (by simp) hh.1 hh.2 r)

theorem solve_pair {a b u v : ℂ} (h : a ≠ b)
    (he : u+v=0) (hf : a*u+b*v=0) : u=0 ∧ v=0 := by
  have hn : a-b ≠ 0 := sub_ne_zero.mpr h
  have hu : u=0 := (mul_eq_zero.mp
    (show (a-b)*u=0 by linear_combination hf-b*he)).resolve_left hn
  exact ⟨hu, by rw [hu,zero_add] at he; exact he⟩

theorem separate_entry {L : ℝ} (hL : 0 < L)
    {a b u v x y U V X Y f g : ℤ → ℂ}
    (h1 : signs L a b (u+U) (v+V) (x+X) (y+Y))
    (h2 : signs L a b (f*u+g*U) (f*v+g*V) (f*x+g*X) (f*y+g*Y))
    (r : ℤ) (hr : (a r)^2 ≠ (b r)^2) (hd : f r ≠ g r) :
    (u r=0 ∧ U r=0) ∧ (v r=0 ∧ V r=0) ∧
    (x r=0 ∧ X r=0) ∧ (y r=0 ∧ Y r=0) := by
  obtain ⟨a₁,b₁,c₁,d₁⟩ := signs_zero hL h1 r hr
  obtain ⟨a₂,b₂,c₂,d₂⟩ := signs_zero hL h2 r hr
  exact ⟨solve_pair hd a₁ a₂, solve_pair hd b₁ b₂, solve_pair hd c₁ c₂,
         solve_pair hd d₁ d₂⟩

end QV.Pole
