import TripRanks
import TripOrbits

noncomputable section
namespace QV.Trial

variable {X Y U : Type*}

/-- An abstract formulation of the transfer induction.
The normal extension only needs to be represented by multisets of its
cuspidal constituents. The two analytic inputs are stated at the bottom. -/
structure CubicData (X Y U : Type*) where
  d : U → ℕ
  up : X → Multiset U
  across : Y → Multiset U
  posF : ∀ x, 0 < mass d (up x)
  posE : ∀ y, 0 < mass d (across y)
  a : U → U
  a3 : ∀ u, a (a (a u)) = u
  same : ∀ u, d (a u) = d u
  stable : ∀ x u, u ∈ up x → a u ∈ up x

namespace CubicData
variable (c : CubicData X Y U)

def n (x : X) := mass c.d (c.up x)
def m (y : Y) := mass c.d (c.across y)
def hit (x : X) (y : Y) := common (c.up x) (c.across y)

theorem restriction_excludes {x : X} {y : Y} {u : U}
    (h : c.up x = {u}) (htest : 2 * c.m y ≤ c.n x) : ¬c.hit x y := by
  intro e
  have a : c.n x ≤ c.m y := singleton_obstruction c.d h e
  have b : 0 < c.n x := c.posF x
  omega

theorem induction_excludes {x : X} {y : Y} {u : U}
    (h : c.across y = {u}) (hu : c.a u ≠ u)
    (htest : 2 * c.n x ≤ 3 * c.m y) : ¬c.hit x y := by
  intro e
  have a : 3 * c.m y ≤ c.n x :=
    orbit_obstruction c.d c.a c.a3 c.same (c.stable x) h hu e
  have b : 0 < c.m y := c.posE y
  omega

theorem all_ranks (B : X → Prop) (I : Y → Prop)
    (splitF : ∀ x, (¬∃ u, c.up x = {u}) →
      B x ∨ ∃ y, 3 * c.m y = c.n x ∧ (I y → B x))
    (splitE : ∀ y, (¬∃ u, c.across y = {u}) → I y)
    (fixedE : ∀ y u, c.across y = {u} → c.a u = u →
      ∃ x, c.n x = c.m y ∧ (B x → I y))
    (testF : ∀ x, (∀ y, 2 * c.m y ≤ c.n x → I y ∧ ¬c.hit x y) → B x)
    (testE : ∀ y, (∀ x, 2 * c.n x ≤ 3 * c.m y → B x ∧ ¬c.hit x y) → I y) :
    (∀ x, B x) ∧ (∀ y, I y) := by
  apply twoDirections c.n c.m c.posF c.posE B I c.hit
  · intro x
    by_cases h : ∃ u, c.up x = {u}
    · obtain ⟨u,hu⟩ := h
      exact Or.inr (Or.inr ⟨fun _ => singleton_obstruction c.d hu, testF x⟩)
    · rcases splitF x h with r | r
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
  · intro y
    by_cases h : ∃ u, c.across y = {u}
    · obtain ⟨u,hu⟩ := h
      by_cases k : c.a u = u
      · exact Or.inr (Or.inl (fixedE y u hu k))
      · exact Or.inr (Or.inr ⟨fun x =>
          orbit_obstruction c.d c.a c.a3 c.same (c.stable x) hu k, testE y⟩)
    · exact Or.inl (splitE y h)
end CubicData

end QV.Trial
