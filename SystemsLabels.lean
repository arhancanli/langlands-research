import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace QV.Systems

variable {G X Y Z I : Type} [Group G] [MulAction G X]

/-- A coloring of distinct simple summands is preserved by all transports. -/
def invariant (G : Type) [Group G] [MulAction G X] (p : X → I) : Prop :=
  ∀ (g : G) x, p (g • x) = p x

def oneOrbit (G : Type) [Group G] [MulAction G X] (q : X → Y) : Prop :=
  ∀ x y, q x = q y → ∃ g : G, g • x = y

theorem two_above (q : X → Y) (p : X → I) (h : invariant G p)
    (hq : oneOrbit G q) {a b : X} (he : q a = q b) : p a = p b := by
  obtain ⟨g,rfl⟩ := hq a b he
  exact (h g a).symm

theorem recover_color (q : X → Y) (p : X → I) (h : invariant G p)
    (hq : oneOrbit G q) (hs : Function.Surjective q) :
    ∃! u : Y → I, ∀ x, u (q x) = p x := by
  choose s es using hs
  refine ⟨p ∘ s, fun x => two_above q p h hq (es (q x)), ?_⟩
  intro v hv
  funext y
  exact (congrArg v (es y).symm).trans (hv _)

theorem tower_recovery (q : X → Y) (t : Y → Z) (p : X → I)
    (u : Y → I) (v : Z → I) (hu : ∀ x, u (q x) = p x)
    (hv : ∀ x, v (t (q x)) = p x) (hs : Function.Surjective q) :
    ∀ y, v (t y) = u y := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact (hv x).trans (hu x).symm

variable [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq Y]
open Finset

theorem trace_of_grouping {A : Type} [AddCommMonoid A] (q : X → Y)
    (t : X → A) (p : X → I) (u : Y → I) (h : ∀ x, u (q x) = p x) (i : I) :
    (∑ y, if u y = i then ∑ x, (if q x = y then t x else 0) else 0) =
      ∑ x, if p x = i then t x else 0 := by
  have e (y : Y) : (if u y = i then ∑ x, (if q x = y then t x else 0) else 0) =
      ∑ x, if q x = y then (if p x = i then t x else 0) else 0 := by
    by_cases hy : u y = i
    · simp only [hy, ↓reduceIte]
      apply sum_congr rfl
      intro x _
      by_cases hx : q x = y
      · simp [hx, ← h x, hy]
      · simp [hx]
    · simp only [hy, ↓reduceIte]
      symm
      apply sum_eq_zero
      intro x _
      by_cases hx : q x = y
      · simp [hx, ← h x, hy]
      · simp [hx]
  simp_rw [e]
  rw [sum_comm]
  simp

end QV.Systems
