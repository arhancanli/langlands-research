import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

noncomputable section
namespace QV.Tame

/-!
The enlarged group has a torus quotient. Right translation takes
a neutral quotient into the chosen fibre, and changes the level.
-/

variable {H Q : Type*} [Group H] [CommGroup Q] (π : H →* Q)

def vertex (h : H) (K : Subgroup H) : Subgroup H :=
  K.comap (MulAut.conj h⁻¹).toMonoidHom

theorem at_vertex (h g : H) (K : Subgroup H) :
    g ∈ vertex h K ↔ h⁻¹ * g * h ∈ K := by
  simp [vertex]

theorem move_quotient (h g : H) :
    π (g * h⁻¹) = 1 ↔ π g = π h := by
  rw [map_mul, map_inv, mul_inv_eq_one]

theorem new_quotient (h g : H) (hg : π g = 1) : π (g * h) = π h := by
  rw [map_mul, hg, one_mul]

theorem correct_frame (g h a b : H)
    (he : π g = π a * π h * π b) :
    ∃ x, π x = 1 ∧ g = a * (x * h) * b := by
  refine ⟨a⁻¹ * g * b⁻¹ * h⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_inv, he]
    group
  · group

theorem vertex_quotient (g h : H) : π (h⁻¹ * g * h) = π g := by
  rw [map_mul, map_mul, map_inv, mul_comm (π h)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

theorem vertex_restriction {A : Type*} (f : H → A) (h g u : H) (K : Subgroup H)
    (hK : ∀ x k, k ∈ K → f (x * k) = f x) (hu : u ∈ vertex h K) :
    f (g * u * h) = f (g * h) := by
  rw [show g * u * h = g * h * (h⁻¹ * u * h) by group]
  exact hK _ _ ((at_vertex h u K).mp hu)

theorem nonzero_restriction {A : Type*} [Zero A] (f : H → A)
    (g a h b : H) (hg : f g ≠ 0)
    (ha : ∀ x, f (a * x) = f x) (hb : ∀ x, f (x * b) = f x)
    (he : π g = π a * π h * π b) :
    ∃ x, π x = 1 ∧ f (x * h) ≠ 0 := by
  obtain ⟨x, hx, e⟩ := correct_frame π g h a b he
  exact ⟨x, hx, by rwa [e, hb, ha] at hg⟩

-- Root valuation changes of a minuscule coweight.
theorem minuscule_bound (k n m : ℤ) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hm : -1 ≤ m) (hp : m ≤ 1) :
    k ≤ n + m ∧ k ≤ n - m ∧ 0 ≤ k + m ∧ 0 ≤ k - m := by
  omega

theorem minuscule_sharp (k m : ℤ) (hm : m = 1 ∨ m = -1) :
    k + m < k ∨ k - m < k := by
  omega

end QV.Tame
