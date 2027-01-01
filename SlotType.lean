import SlotTrace
import SlotField

noncomputable section
namespace QV.Lifting

open LinearMap

/-- One operator and one trace character detect every parabolic block at once. -/
theorem universal_trace (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Finite K] [FiniteDimensional k K] {B : Type*} (ψ : k → B) (b : B)
    (hn : ∃ c, ψ c ≠ b) :
    ∃ A : Module.End k K, ∀ W : Submodule k K, W ≠ ⊥ → W ≠ ⊤ →
      ∃ X : Module.End k K, radicalBlock W X ∧ X * X = 0 ∧ ψ (trace k K (A * X)) ≠ b := by
  obtain ⟨A,hA⟩ := elliptic_exists k K
  refine ⟨A, fun W hw ht => ?_⟩
  obtain ⟨X,hX,hc⟩ := character_detects ψ b hn A W (hA W hw ht)
  exact ⟨X,hX,radical_square W hX hX,hc⟩

theorem additive_character {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {J : Type*} [Group J] (D : J → Module.End k V)
    (hd : ∀ x y, D (x*y) = D x + D y)
    {B : Type*} [Monoid B] (ψ : k → B) (hp : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (A : Module.End k V) (x y : J) :
    ψ (trace k V (A * D (x*y))) =
    ψ (trace k V (A * D x)) * ψ (trace k V (A * D y)) := by
  rw [hd, mul_add, map_add, hp]

/-- Vanishing of the inducing function on a set of representatives.
Every test uses an element in the intersection of two translated actions. -/
theorem no_parabolic_vectors {G E V : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V] (f : G → V) (J U T : Set G)
    (ψ : G → E)
    (left : ∀ u ∈ U, ∀ x, f (u * x) = f x)
    (right : ∀ j ∈ J, ∀ x, f (x * j) = ψ j • f x)
    (meet : ∀ x ∈ T, ∃ u ∈ U, ∃ j ∈ J, u * x = x * j ∧ ψ j ≠ 1)
    (determined : (∀ x ∈ T, f x = 0) → f = 0) : f = 0 := by
  apply determined
  intro x hx
  obtain ⟨u,hu,j,hj,eq,hne⟩ := meet x hx
  have vz : (ψ j - 1) • f x = 0 := by
    rw [sub_smul, one_smul, ← right j hj x, ← eq, left u hu x, sub_self]
  exact (smul_eq_zero.mp vz).resolve_left (sub_ne_zero.mpr hne)

end QV.Lifting
