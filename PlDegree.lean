import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Action.Defs

/-! Counting distinct generic parameters in a family. The two degrees
are computed on the torus before passing to either quotient. -/
namespace QV.Plancherel

theorem consecutive_frames {G : Type*} [Group G] {s t : G} (d : ℕ)
    (h : s ^ d = t ^ d) (h' : s ^ (d+1) = t ^ (d+1)) : s = t := by
  rw [pow_succ, pow_succ, h] at h'
  exact mul_left_cancel h'

theorem faithful_frame_list {G I A : Type*} [Group G] (deg : I → ℕ) (a : I → G → A)
    (h : ∀ i, Function.Injective (a i)) (i j : I) (hj : deg j = deg i + 1) :
    Function.Injective (fun s : G => fun l => a l (s ^ deg l)) := by
  intro s t he
  apply consecutive_frames (deg i) (h i (congrFun he i))
  rw [← hj]
  exact h j (congrFun he j)

variable {S Y U W : Type*} [Fintype S] [Fintype Y] [Fintype U] [Fintype W]
variable [Group U] [MulAction U S]

omit [Fintype Y] in
theorem orbit_fiber_size [DecidableEq Y] (p : S → Y) (y : Y)
    (s : S) (hs : p s = y) (hfree : Function.Injective (fun g : U => g • s))
    (hinv : ∀ g : U, p (g • s) = p s)
    (hfull : ∀ t, p t = p s → ∃ g : U, g • s = t) :
    Fintype.card {t // p t = y} = Fintype.card U := by
  let f : U → {t // p t = y} := fun g => ⟨g • s, (hinv g).trans hs⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact hfree (congrArg Subtype.val h)
    · intro t
      obtain ⟨g, hg⟩ := hfull t.val (t.property.trans hs.symm)
      exact ⟨g, Subtype.ext hg⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem quotient_degree (p : S → Y) (onto : Function.Surjective p)
    (free : ∀ s : S, Function.Injective (fun g : U => g • s))
    (inv : ∀ s, ∀ g : U, p (g • s) = p s)
    (full : ∀ t s, p t = p s → ∃ g : U, g • s = t) :
    Fintype.card S = Fintype.card Y * Fintype.card U := by
  classical
  have hsize : ∀ y, Fintype.card {s // p s = y} = Fintype.card U := by
    intro y
    obtain ⟨s, hs⟩ := onto y
    exact orbit_fiber_size p y s hs (free s) (inv s) (fun t => full t s)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
  simp [hsize]

theorem family_multiplicity (e : W ≃ S) (p : S → Y) (onto : Function.Surjective p)
    (free : ∀ s : S, Function.Injective (fun g : U => g • s))
    (inv : ∀ s, ∀ g : U, p (g • s) = p s)
    (full : ∀ t s, p t = p s → ∃ g : U, g • s = t) :
    Fintype.card Y = Fintype.card W / Fintype.card U := by
  have hp : 0 < Fintype.card U := Fintype.card_pos
  rw [Fintype.card_congr e, quotient_degree p onto free inv full, Nat.mul_div_cancel _ hp]

end QV.Plancherel
