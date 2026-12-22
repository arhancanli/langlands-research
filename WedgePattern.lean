import Mathlib.Data.Nat.Basic

noncomputable section
namespace QV.Exterior

/-! Shift coefficients count the translates starting at each
integer. For a four-point pattern the disjoint union has the
same coefficients as a disjoint union of four-term intervals. -/

def earlier (T : ℕ → ℕ) (n i : ℕ) := if i ≤ n then T (n-i) else 0

def piled (a b : ℕ) (T : ℕ → ℕ) (n : ℕ) :=
  T n + earlier T n a + earlier T n b + earlier T n (a+b)

def Pattern (a b : ℕ) : Prop :=
  ∃ T U : ℕ → ℕ, T 0 = 1 ∧ ∀ n,
    piled a b T n = piled 1 2 U n ∧ piled a b T n ≤ 1

def FinitePattern (a b : ℕ) : Prop :=
  ∃ T U : ℕ → ℕ, T 0 = 1 ∧
    (∀ n, piled a b T n = piled 1 2 U n ∧ piled a b T n ≤ 1) ∧
    ∃ r, ∀ n, r ≤ n → T n = 0 ∧ U n = 0

theorem pattern_of_finite {a b : ℕ} (p : FinitePattern a b) : Pattern a b := by
  obtain ⟨T,U,h,g,_⟩ := p
  exact ⟨T,U,h,g⟩

end QV.Exterior
