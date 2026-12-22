import OrbitDelta

noncomputable section
namespace QV.Orbit

/-! Each pair of determinant labels can be moved to a real pair.
The label for the real embedding is a(s) with s a product c'c. -/
open Function
variable {G J : Type*} [Group G] [CommGroup J]

theorem real_ratio (a b : G →* J) (onto : Surjective a)
    (S : Set G) (idS : 1 ∈ S) (full : generated S)
    (test : ∀ s ∈ S, b s = (a s)⁻¹)
    (t : J) (cyc : ∀ j, ∃ k : ℕ, t^k = j) (u v : J) :
    ∃ s ∈ S, ∃ g, a g * u = a s * (b g * v) := by
  obtain ⟨s,hs,g,hg⟩ := one_generator a onto S idS full t cyc (u/v)
  refine ⟨s,hs,g⁻¹,?_⟩
  have h : a s * (a g)^2 * v = u := by rw [hg, div_mul_cancel]
  rw [map_inv, map_inv, inversion a b S full test, inv_inv, ← h, pow_two]
  simp only [← mul_assoc]
  rw [mul_comm (a g)⁻¹ (a s), mul_assoc (a s) (a g)⁻¹, inv_mul_cancel, mul_one]

theorem real_swap (z u v : J) :
    (z*v, z⁻¹*u) = (u,v) ↔ u = z*v := by
  constructor
  · intro h
    exact (congrArg Prod.fst h).symm
  · rintro rfl
    simp

theorem real_branch {X : Type*} (D : X → J)
    (a b : G →* J) (onto : Surjective a)
    (S : Set G) (idS : 1 ∈ S) (full : generated S)
    (test : ∀ s ∈ S, b s = (a s)⁻¹)
    (t : J) (cyc : ∀ j, ∃ k : ℕ, t^k = j)
    (same : X → X → X → X → Prop)
    (move : ∀ u v x y g, D x = a g * D u → D y = b g * D v → same u v x y)
    (right : ∀ v, ∀ g : G, ∃ y, D y = b g * D v)
    (flip : G → X → X) (hflip : ∀ s ∈ S, ∀ y, D (flip s y) = a s * D y)
    (u v : X) : ∃ s ∈ S, ∃ y, same u v (flip s y) y := by
  obtain ⟨s,hs,g,hg⟩ := real_ratio a b onto S idS full test t cyc (D u) (D v)
  obtain ⟨y,hy⟩ := right v g
  exact ⟨s,hs,y,move u v _ _ g (by rw [hflip s hs, hy, hg]) hy⟩

end QV.Orbit
