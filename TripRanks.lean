import Mathlib.Data.Nat.Basic

noncomputable section
namespace QV.Trial

/-- Ranks decrease strictly in either direction of the procedure. -/
theorem towardsInduction {m n : ℕ} (hn : 0 < n) (h : 2 * m ≤ n) :
    7 * m < 4 * n := by omega

theorem towardsRestriction {m n : ℕ} (hm : 0 < m) (h : 2 * n ≤ 3 * m) :
    4 * n < 7 * m := by omega

theorem roundTrip {m n k : ℕ} (hn : 0 < n) (h : 2 * m ≤ n) (g : 2 * k ≤ 3 * m) :
    4 * k ≤ 3 * n ∧ k < n := by omega

theorem fourthDegreeLoop (m : ℕ) :
    (2 * m ≤ 2 * m) ∧ (2 * (2 * m) ≤ 4 * m) := by omega

theorem noFourthWeights (a b : ℕ) :
    ¬ ((∀ m n : ℕ, 0 < n → 2 * m ≤ n → b * m < a * n) ∧
       (∀ m n : ℕ, 0 < m → 2 * n ≤ 4 * m → a * n < b * m)) := by
  rintro ⟨h,g⟩
  exact (Nat.lt_asymm (h 1 2 (by decide) (by decide)) (g 1 2 (by decide) (by decide)))

variable {X Y : Type*}

/-- At a nonsplit upper orbit the appropriate converse implication applies.
Each split orbit instead has a cyclic construction or a smaller companion.
The two propositions may depend on the entire cuspidal datum. -/
theorem twoDirections (n : X → ℕ) (m : Y → ℕ)
    (px : ∀ x, 0 < n x) (py : ∀ y, 0 < m y)
    (B : X → Prop) (I : Y → Prop) (meetAtTop : X → Y → Prop)
    (bx : ∀ x, B x ∨ (∃ y, 3 * m y = n x ∧ (I y → B x)) ∨
      ((∀ y, meetAtTop x y → n x ≤ m y) ∧
       ((∀ y, 2 * m y ≤ n x → I y ∧ ¬meetAtTop x y) → B x)))
    (iy : ∀ y, I y ∨ (∃ x, n x = m y ∧ (B x → I y)) ∨
      ((∀ x, meetAtTop x y → 3 * m y ≤ n x) ∧
       ((∀ x, 2 * n x ≤ 3 * m y → B x ∧ ¬meetAtTop x y) → I y))) :
    (∀ x, B x) ∧ (∀ y, I y) := by
  have both (k : ℕ) : (∀ x, 4 * n x ≤ k → B x) ∧
      (∀ y, 7 * m y ≤ k → I y) := by
    induction k with
    | zero =>
      constructor
      · intro x hx
        have := px x
        omega
      · intro y hy
        have := py y
        omega
    | succ k ih =>
      constructor
      · intro x hx
        have hp := px x
        rcases bx x with h | ⟨y,eq,go⟩ | ⟨lb,go⟩
        · exact h
        · exact go (ih.2 y (by omega))
        · apply go
          intro y hy
          exact ⟨ih.2 y (by omega), fun e => by have := lb y e; omega⟩
      · intro y hy
        have hp := py y
        rcases iy y with h | ⟨x,eq,go⟩ | ⟨lb,go⟩
        · exact h
        · exact go (ih.1 x (by omega))
        · apply go
          intro x hx
          exact ⟨ih.1 x (by omega), fun e => by have := lb x e; omega⟩
  exact ⟨fun x => (both _).1 x le_rfl, fun y => (both _).2 y le_rfl⟩

end QV.Trial
