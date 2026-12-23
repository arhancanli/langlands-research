import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace QV.Twists

open Finset

/-- An integral jump difference cannot give a proper fractional power
of the cyclotomic character. The strict inequalities encode the local
bound on the ratio. -/
theorem no_jump_ratio (i j m b : ℤ) (hb : 0 < b) (hne : i ≠ j)
    (hl : -b < m) (hr : m < b) : b*(i-j) ≠ m := by
  intro he
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 : i-j ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left h1 hb.le]
  · have h1 : 1 ≤ i-j := by omega
    linarith [mul_le_mul_of_nonneg_left h1 hb.le]

/-- If two integer valuation columns have a nonzero minor then their
reductions are independent at every prime that avoids the minor. -/
theorem minor_test {k : Type*} [Field k] (f : ℤ →+* k) (a b c d : ℤ)
    (h : f (a*d-b*c) ≠ 0) (x y : k)
    (he : f a*x+f b*y=0) (hf : f c*x+f d*y=0) : x=0 ∧ y=0 := by
  constructor
  · apply (mul_eq_zero.mp _).resolve_left h
    simp only [map_sub,map_mul]
    linear_combination (f d)*he-(f b)*hf
  · apply (mul_eq_zero.mp _).resolve_left h
    simp only [map_sub,map_mul]
    linear_combination -(f c)*he+(f a)*hf

theorem saturated_test {k : Type*} [Field k] (f : ℤ →+* k) (a b c d p : ℤ)
    (h : f (a*d-b*c) ≠ 0) (hp : f p = 0) (x y s t : ℤ)
    (he : a*x+b*y=p*s) (hf : c*x+d*y=p*t) : f x=0 ∧ f y=0 := by
  apply minor_test f a b c d h
  · simpa [map_add,map_mul,hp] using congrArg f he
  · simpa [map_add,map_mul,hp] using congrArg f hf

/-- Counting coordinates of a ray class character after imposing the
unit relations. -/
theorem relation_kernel {k A B : Type*} [Field k] [Fintype k]
    [Fintype A] [Fintype B] (h : Fintype.card B < Fintype.card A)
    (φ : (A → k) →ₗ[k] (B → k)) :
    ∃ x, x≠0 ∧ φ x=0 := by
  classical
  have hc : Fintype.card (B → k) < Fintype.card (A → k) := by
    rw [Fintype.card_fun,Fintype.card_fun]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card h
  obtain ⟨x,y,he,hn⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hc
  exact ⟨x-y,sub_ne_zero.mpr he,by rw [map_sub,hn,sub_self]⟩

end QV.Twists
