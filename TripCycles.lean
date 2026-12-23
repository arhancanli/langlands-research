import TripOrbits

noncomputable section
namespace QV.Trial

variable {U : Type*}

/-- The two permutations on labels in the upper fibre. -/
structure SixAction (U : Type*) where
  a : U → U
  b : U → U
  a3 : ∀ u, a (a (a u)) = u
  b2 : ∀ u, b (b u) = u
  flip : ∀ u, b (a u) = a (a (b u))

namespace SixAction
variable (g : SixAction U)

theorem twice_flip (u : U) : g.b (g.a (g.a u)) = g.a (g.b u) := by
  rw [g.flip, g.flip, g.a3]

theorem rest_fixed {u : U} (h : g.a u = u) : g.a (g.b u) = g.b u := by
  rw [← g.twice_flip u, h, h]

theorem cyclic_neighbours {u : U} (ha : g.a u ≠ u) (hb : g.b u = u) :
    g.b (g.a u) = g.a (g.a u) ∧ g.b (g.a (g.a u)) = g.a u ∧
    g.b (g.a u) ≠ g.a u ∧ g.b (g.a (g.a u)) ≠ g.a (g.a u) := by
  have h := (three_distinct g.a g.a3 ha).2.2
  simp only [g.twice_flip, g.flip, hb]
  exact ⟨trivial,trivial,Ne.symm h,h⟩

def inCycle (u w : U) : Prop := w = u ∨ w = g.a u ∨ w = g.a (g.a u)

theorem fixed_in_three {u : U} (ha : g.a u ≠ u) (h : g.inCycle u (g.b u)) :
    ∃! w, g.inCycle u w ∧ g.b w = w := by
  obtain ⟨n,m,k⟩ := three_distinct g.a g.a3 ha
  have h2 := g.twice_flip u
  have h1 := g.flip u
  rcases h with h | h | h
  · exact ⟨u,⟨Or.inl rfl,h⟩,by
      rintro w ⟨rfl | rfl | rfl,e⟩
      · rfl
      · rw [h1,h] at e
        exact (k e.symm).elim
      · rw [h2,h] at e
        exact (k e).elim⟩
  · refine ⟨g.a (g.a u),⟨Or.inr (Or.inr rfl), h2.trans (congrArg g.a h)⟩,?_⟩
    rintro w ⟨rfl | rfl | rfl,e⟩
    · exact (n (e.symm.trans h)).elim
    · rw [h1,h,g.a3] at e
      exact (n e).elim
    · rfl
  · refine ⟨g.a u,⟨Or.inr (Or.inl rfl), by rw [h1,h,g.a3]⟩,?_⟩
    rintro w ⟨rfl | rfl | rfl,e⟩
    · exact (m (e.symm.trans h)).elim
    · rfl
    · rw [h2,h,g.a3] at e
      exact (m e).elim

theorem disjoint_cycles {u : U} (h : ¬g.inCycle u (g.b u)) {z : U}
    (hz : g.inCycle u z) : ¬g.inCycle (g.b u) z := by
  have turn {v x : U} (hx : g.inCycle v x) : g.inCycle v (g.a x) := by
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (g.a3 _)
  intro k
  rcases k with k | k | k
  · exact h (k ▸ hz)
  · rw [k] at hz
    have j := turn (turn hz)
    rw [g.a3] at j
    exact h j
  · rw [k] at hz
    have j := turn hz
    rw [g.a3] at j
    exact h j

theorem cyclic_cases (u : U) :
    (g.a u = u ∧ g.b u = u) ∨
    (g.a u = u ∧ g.b u ≠ u ∧ g.a (g.b u) = g.b u) ∨
    (g.a u ≠ u ∧ ∃! w, g.inCycle u w ∧ g.b w = w) ∨
    (g.a u ≠ u ∧ ∀ w, g.inCycle u w → ¬g.inCycle (g.b u) w) := by
  by_cases e : g.a u = u
  · by_cases j : g.b u = u
    · exact Or.inl ⟨e,j⟩
    · exact Or.inr (Or.inl ⟨e,j,g.rest_fixed e⟩)
  · by_cases j : g.inCycle u (g.b u)
    · exact Or.inr (Or.inr (Or.inl ⟨e,g.fixed_in_three e j⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e,fun _ => g.disjoint_cycles j⟩))

end SixAction

end QV.Trial
