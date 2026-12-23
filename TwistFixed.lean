import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.ByContra

noncomputable section
namespace QV.Twists

open Filter

/-- A finite characteristic-zero spectrum suffices. The range of primes
at which comparisons are omitted may vary with the auxiliary level. -/
theorem lift_fixed {L P V A : Type*} [Finite P] {l : Filter L} [l.NeBot]
    (c : P → V → A) (target : V → A) (red : L → A → A → Prop)
    (choice : L → P)
    (hclosed : ∀ a b, a ≠ b → ∀ᶠ t in l, ¬red t a b)
    (h : ∀ v, ∀ᶠ t in l, red t (c (choice t) v) (target v)) :
    ∃ x, c x = target := by
  classical
  by_contra! hn
  have he : ∀ p, ∃ v, c p v ≠ target v :=
    fun p => Function.ne_iff.mp (hn p)
  choose v hv using he
  have hall : ∀ᶠ t in l, ∀ x, red t (c (choice t) (v x)) (target (v x)) ∧
      ¬red t (c x (v x)) (target (v x)) := by
    rw [eventually_all]
    exact fun x => (h (v x)).and (hclosed _ _ (hv x))
  obtain ⟨t,ht⟩ := hall.exists
  exact (ht (choice t)).2 (ht (choice t)).1

/-- A nonempty summand after base change is stable, and the full set of
distinct cusps at the top is transitive. -/
theorem orbit_cover {G A B : Type*} [Nonempty A] (act : G → A → A)
    (htrans : ∀ x y, ∃ g, act g x = y) (owner : A → B)
    (hstable : ∀ g x, owner (act g x)=owner x)
    (hs : Function.Surjective owner) : Subsingleton B := by
  constructor
  intro b c
  obtain ⟨x,rfl⟩ := hs b
  obtain ⟨y,rfl⟩ := hs c
  obtain ⟨g,rfl⟩ := htrans x y
  exact (hstable g x).symm

end QV.Twists
