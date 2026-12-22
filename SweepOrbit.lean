import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.CharP.Reduced

noncomputable section
namespace QV.Sweep

/-! Non-étale orbit maps. Graded descent to a finite generating
set and a mixed characteristic example of a radicial orbit map. -/

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

-- weights, and the statement supplied by base change of the
-- quotient by positive degree elements, written in submodule form
theorem finite_by_degree (P : ℕ → Submodule R A) (low : Finset A)
    (cover : ∀ x, ∃ n, x ∈ P n)
    (lower : ∀ n, P n ≤ Submodule.span R (low : Set A) ⊔ ⨆ j < n, P j) :
    Module.Finite R A := by
  have h : ∀ n, P n ≤ Submodule.span R (low : Set A) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      exact (lower n).trans (sup_le le_rfl (iSup_le fun j => iSup_le fun hj => ih j hj))
  refine ⟨⟨low, top_unique ?_⟩⟩
  intro x _
  obtain ⟨n, hn⟩ := cover x
  exact h n hn

variable {p : ℕ} {k : Type*} [Field k]

def arc (p : ℕ) (x : k) := ((p : k)*x, x^p)

theorem generic_arc (hp : (p : k) ≠ 0) :
    Function.Injective (arc (k := k) p) := by
  intro x y e
  exact mul_left_cancel₀ hp (congrArg Prod.fst e)

theorem special_arc [Fact p.Prime] [CharP k p] :
    Function.Injective (arc (k := k) p) := by
  intro x y e
  exact frobenius_inj k p (congrArg Prod.snd e)

theorem arc_equation (p : ℕ) (x : k) :
    (arc p x).1 ^ p = (p : k)^p * (arc p x).2 := by simp [arc, mul_pow]

theorem special_translation [Fact p.Prime] [CharP k p] (x y : k) :
    arc p (x + y) = arc p x + arc p y := by
  ext <;> simp [arc, mul_add, add_pow_char]

theorem special_axis [Fact p.Prime] [CharP k p] (x : k) :
    arc p x = ((0,x^p) : k × k) := by simp [arc]

theorem invisible_translation [Fact p.Prime] [CharP R p] (x d : R) (h : d^2 = 0) :
    ((p : R)*(x+d), (x+d)^p) = ((p : R)*x, x^p) := by
  have hd := pow_eq_zero_of_le (Fact.out : p.Prime).two_le h
  simp [add_pow_char, hd]

end QV.Sweep
