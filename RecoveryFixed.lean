import RecoveryFourier
import Mathlib.RepresentationTheory.Character

/-! The input is equality of ranks of invariant spaces on every
subnormal subgroup after arbitrary one-dimensional twists. -/
noncomputable section
open Representation
namespace QV.Recovery

variable {G : Type*} [Group G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

def twistingLine (H : Subgroup G) (ψ : AddChar (Additive (Abelianization H)) ℂ) :
    H →* ℂ where
  toFun x := ψ (Additive.ofMul (Abelianization.of x))
  map_one' := by rw [map_one]; exact ψ.map_zero_eq_one
  map_mul' x y := by rw [map_mul]; exact ψ.map_add_eq_mul _ _

def twisted (H : Subgroup G) (χ : H →* ℂ) : Representation ℂ H V where
  toFun x := χ x • ρ (x:G)
  map_one' := by simp
  map_mul' x y := by simp [mul_smul]; exact smul_comm _ _ _

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem twisted_trace (H : Subgroup G) (χ : H →* ℂ) (x : H) :
    (twisted ρ H χ).character x = ρ.character x * χ x := by
  change LinearMap.trace ℂ V (χ x • ρ (x:G)) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

def tested :=
  ∀ H : Subgroup G, H.IsSubnormal → ∀ χ : H →* ℂ,
    Module.finrank ℂ (twisted ρ H χ).invariants = Module.finrank ℂ (twisted σ H χ).invariants

theorem line_tests (H : Subgroup G) [Fintype H] (ht : ∀ χ : H →* ℂ,
    Module.finrank ℂ (twisted ρ H χ).invariants = Module.finrank ℂ (twisted σ H χ).invariants) :
    linearTest fun x : H => (ρ.character - σ.character) x := by
  intro ψ
  let χ := twistingLine H ψ
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have he : ∑ x, (twisted ρ H χ).character x = ∑ x, (twisted σ H χ).character x := by
    apply mul_left_cancel₀ (inv_ne_zero hn)
    rw [card_inv_mul_sum_char_eq_finrank,card_inv_mul_sum_char_eq_finrank,ht]
  simp_rw [twisted_trace] at he
  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr he

theorem tests_zero (ht : tested ρ σ) (H : Subgroup G) (hH : H.IsSubnormal) [Fintype H] :
    linearTest fun x : H => (ρ.character - σ.character) x := by
  exact line_tests ρ σ H (ht H hH)

theorem tested_traces [Finite G] (A : Subgroup G) [A.Normal] [Group.IsNilpotent (G ⧸ A)]
    (hc : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (ht : tested ρ σ) :
    ρ.character = σ.character := by
  apply sub_eq_zero.mp
  apply abelian_by_nilpotent A hc
  · intro a x
    simp
  · intro H hH _
    exact tests_zero ρ σ ht H hH

end QV.Recovery
