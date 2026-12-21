import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed sum of actual irreducible characters, with a local test at
each group element. We only need an upper bound on its modulus. -/
noncomputable section
open Finset CategoryTheory
namespace QV.Divisor

variable {G ι : Type} [Group G] [Fintype ι]
variable (V : ι → FDRep ℂ G) (a : ι → ℤ)

def value (g : G) : ℂ := ∑ i, (a i:ℂ) * (V i).character g

theorem class_invariant (g x : G) : value V a (x*g*x⁻¹) = value V a g := by
  unfold value
  simp only [FDRep.char_conj]

theorem central (c : G) (u : ℂ)
    (hc : ∀ i g, (V i).character (c*g) = u*(V i).character g) (g : G) :
    value V a (c*g) = u*value V a g := by
  simp only [value,hc,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem vanishes (g x c : G) (u : ℂ) (hu : u ≠ 1)
    (hc : ∀ i g, (V i).character (c*g) = u*(V i).character g)
    (he : x*g*x⁻¹ = c*g) : value V a g = 0 := by
  have ht := class_invariant V a g x
  rw [he,central V a c u hc] at ht
  exact (mul_eq_zero.mp (show (u-1)*value V a g = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact ht)).resolve_left (sub_ne_zero.mpr hu)

def Separated : Prop := ∀ i j, Nonempty (V i ≅ V j) → i = j

variable [Fintype G]

omit [Fintype ι] in
theorem orthogonal [DecidableEq ι] [∀ i, Simple (V i)] (hV : Separated V) (i j : ι) :
    ∑ g : G, (V i).character g * (V j).character g⁻¹ =
      (if i = j then (Nat.card G : ℂ) else 0) := by
  classical
  have hn : (Nat.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have ht := FDRep.char_orthonormal (V i) (V j)
  have heq := congrArg (fun t : ℂ => (Nat.card G:ℂ)*t) ht
  rw [mul_inv_cancel_left₀ hn] at heq
  rw [heq]
  by_cases he : i = j
  · subst j
    simp
  · have hh : ¬ Nonempty (V i ≅ V j) := fun h => he (hV _ _ h)
    simp [he,hh]

theorem parseval [∀ i, Simple (V i)] (hV : Separated V) :
    ∑ g : G, value V a g * value V a g⁻¹ =
        (Nat.card G:ℂ) * ∑ i, (a i:ℂ)^2 := by
  classical
  unfold value
  simp only [sum_mul_sum]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have hp (j : ι) :
      ∑ g, (a i:ℂ)*(V i).character g * ((a j:ℂ)*(V j).character g⁻¹) =
        (a i:ℂ)*a j * (if i = j then (Nat.card G:ℂ) else 0) := by
    rw [← orthogonal V hV i j,mul_sum]
    apply sum_congr rfl
    intro g _
    ring
  simp only [hp]
  simp [mul_ite,pow_two,mul_comm,mul_assoc]

end QV.Divisor
