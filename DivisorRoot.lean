import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Group

/-! Unnormalized class sums give a monomial root when all elements
outside the scalar subgroup are killed by central commutators. -/
noncomputable section
open Finset
namespace QV.DivisorRoot
variable {G : Type*} [Group G] [Fintype G]

def liftSum (f : G → ℂ) (g : G) := ∑ x : G, f (x*g*x⁻¹)

theorem conjugate (f : G → ℂ) (g t : G) :
    liftSum f (t*g*t⁻¹) = liftSum f g := by
  unfold liftSum
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro x
  change f _ = f (x*t*g*(x*t)⁻¹)
  congr 1
  group

theorem multiply (f : G → ℂ) (g c : G) (u : ℂ)
    (hc : ∀ x : G, x*c = c*x)
    (hu : ∀ g, f (c*g) = u*f g) :
    liftSum f (c*g) = u*liftSum f g := by
  unfold liftSum
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,hc,mul_assoc c,mul_assoc c,hu]

theorem irregular (f : G → ℂ) (g t c : G) (u : ℂ)
    (hc : ∀ x : G, x*c = c*x)
    (hu : ∀ g, f (c*g) = u*f g)
    (hx : u ≠ 1) (he : t*g*t⁻¹ = c*g) : liftSum f g = 0 := by
  have ht := conjugate f g t
  rw [he,multiply f g c u hc hu] at ht
  exact (mul_eq_zero.mp (show (u-1)*liftSum f g = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact ht)).resolve_left (sub_ne_zero.mpr hx)

variable (Z : Subgroup G)

def killed (f : G → ℂ) (g : G) : Prop := ∃ t c : G, ∃ u : ℂ,
  (∀ x : G, x*c = c*x) ∧ (∀ g, f (c*g) = u*f g) ∧ u ≠ 1 ∧ t*g*t⁻¹ = c*g

theorem class_formula (f : G → ℂ)
    (hz : ∀ c ∈ Z, ∀ x : G, x*c = c*x)
    (hk : ∀ g, g ∉ Z → f g ≠ 0 → killed f g)
    (g : G) (h : g ∉ Z) : liftSum f g = 0 := by
  by_cases he : ∃ x : G, f (x*g*x⁻¹) ≠ 0
  · obtain ⟨x,hx⟩ := he
    have hn : x*g*x⁻¹ ∉ Z := by
      intro ha
      apply h
      have hh := hz _ ha x⁻¹
      have hi : g = x*g*x⁻¹ := by
        calc
          g = x⁻¹*(x*g*x⁻¹)*x := by group
          _ = _ := by rw [hh]; group
      exact hi.symm ▸ ha
    obtain ⟨t,c,u,hc,hu,h1,ht⟩ := hk _ hn hx
    rw [← conjugate f g x]
    exact irregular f _ t c u hc hu h1 ht
  push Not at he
  exact sum_eq_zero fun x _ => he x

theorem scalar (f : G → ℂ) (g : G) (hg : ∀ x : G, x*g = g*x) :
    liftSum f g = Fintype.card G * f g := by
  unfold liftSum
  simp [hg]

theorem same_sum (f r : G → ℂ)
    (hz : ∀ c ∈ Z, ∀ x : G, x*c = c*x)
    (hk : ∀ g, g ∉ Z → f g ≠ 0 → killed f g)
    (hi : ∀ g ∈ Z, f g = r g)
    (ho : ∀ g, g ∉ Z → r g = 0) :
    liftSum f = liftSum r := by
  funext g
  by_cases hg : g ∈ Z
  · rw [scalar f g (hz _ hg),scalar r g (hz _ hg),hi _ hg]
  · rw [class_formula Z f hz hk g hg, class_formula Z r hz _ g hg]
    exact fun x h hx => (hx (ho _ h)).elim

end QV.DivisorRoot
