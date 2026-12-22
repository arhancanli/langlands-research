import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Choose

noncomputable section
namespace QV.Rim

/-! Killing the source action while retaining both determinant signs.
A finite p-group for odd p has odd exponent and a terminating derived
series. We use those properties explicitly. -/

open Function

variable {Γ G U : Type*} [Group Γ] [Group G] [Group U]

def delta (x y : Γ) : Γ := x * y * x⁻¹ * y⁻¹

def GeneratedSteps (D : Set G) : Prop :=
  ∀ S : Subgroup G, (∀ x ∈ D, ∀ y ∈ D, delta x y ∈ S) → ∀ x ∈ D, x ∈ S

theorem map_delta (f : Γ →* G) (x y : Γ) :
    f (delta x y) = delta (f x) (f y) := by simp [delta]

theorem keep_derived (a : Γ →* G) (ha : Surjective a) (b : Γ →* U)
    (D : Set G) (perfect : GeneratedSteps D)
    (B : ℕ → Subgroup U) (init : B 0 = ⊤)
    (step : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, delta x y ∈ B (j+1)) :
    ∀ j, ∀ x ∈ D, x ∈ ((B j).comap b).map a := by
  intro j
  induction j with
  | zero =>
    intro x _
    obtain ⟨t,ht⟩ := ha x
    exact ⟨t, by rw [init]; simp, ht⟩
  | succ j ih =>
    apply perfect
    intro x hx y hy
    obtain ⟨s,hs,rfl⟩ := ih _ hx
    obtain ⟨t,ht,rfl⟩ := ih _ hy
    refine ⟨delta s t, ?_, map_delta a s t⟩
    change b (delta s t) ∈ B (j+1)
    rw [map_delta]
    exact step j _ hs _ ht

theorem keep_signs (a : Γ →* G) (ha : Surjective a) (b : Γ →* U)
    (D : Set G) (perfect : GeneratedSteps D) (squares : ∀ x : G, x^2 ∈ D)
    (B : ℕ → Subgroup U) (init : B 0 = ⊤)
    (step : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, delta x y ∈ B (j+1))
    (d k : ℕ) (terminal : B d = ⊥) (odd_exponent : ∀ u : U, u^(2*k+1) = 1) :
    ∀ x, ∃ g, b g = 1 ∧ a g = x := by
  intro x
  obtain ⟨s,hs⟩ := ha x
  obtain ⟨t,ht,et⟩ :=
    keep_derived a ha b D perfect B init step d _ (squares x)
  have bt : b t = 1 := by simpa [Subgroup.mem_comap, terminal] using ht
  refine ⟨(t^k)⁻¹ * s^(2*k+1), ?_, ?_⟩
  · simp [bt, odd_exponent]
  · rw [map_mul, map_inv, map_pow, map_pow, hs, et, pow_succ x (2*k), pow_mul]
    exact inv_mul_cancel_left _ _

theorem signs_move_branches {X : Type*} (branch : G → X) (h : Surjective branch)
    (a : Γ →* G) (b : Γ →* U) (act : Γ → X → X)
    (rule : ∀ g, b g = 1 → ∀ t, act g (branch t) = branch (a g * t))
    (retained : ∀ x, ∃ g, b g = 1 ∧ a g = x) :
    ∀ x y, ∃ g, act g x = y := by
  intro x y
  obtain ⟨s,rfl⟩ := h x
  obtain ⟨t,rfl⟩ := h y
  obtain ⟨g,hg,ag⟩ := retained (t*s⁻¹)
  exact ⟨g, by rw [rule _ hg, ag]; simp⟩

end QV.Rim
