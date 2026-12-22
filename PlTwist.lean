import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-!
Central translation on a twisted conjugacy quotient. A lift of every
twisted stabilizer commuting with the transporter is exactly the
condition needed for the deck action to be free.
-/
namespace QV.Plancherel

variable {U G : Type*} [Group U] [Group G]

def fixesOver (π : U →* G) (θ : U ≃* U) (x g : U) : Prop :=
  π (g * x) = π (x * θ g)

def noObstruction (π : U →* G) (θ : U ≃* U) (x : U) : Prop :=
  ∀ g : U, fixesOver π θ x g → g * x = x * θ g

theorem free_iff_noObstruction (π : U →* G) (θ : U ≃* U) (x : U) :
    (∀ z g : U, π z = 1 → g * x = z * x * θ g → z = 1) ↔
      noObstruction π θ x := by
  constructor
  · intro h g hg
    let z := (g * x) * (x * θ g)⁻¹
    have hz : π z = 1 := by
      unfold z
      rw [map_mul, map_inv, show π (g * x) = π (x * θ g) from hg,
        mul_inv_cancel]
    have he : g * x = z * x * θ g := by
      rw [mul_assoc z]
      exact (inv_mul_cancel_right _ _).symm
    rw [h z g hz he, one_mul] at he
    exact he
  · intro h z g hz he
    have hv : fixesOver π θ x g := by
      unfold fixesOver
      rw [he, mul_assoc z, map_mul, hz, one_mul]
    exact mul_right_cancel ((mul_assoc z x (θ g)).symm.trans
      (he.symm.trans ((h g hv).trans (one_mul _).symm)))

theorem separate_lifts {I Z B : Type*} [Group Z]
    (π : U →* G) (θ : U ≃* U) (x : I → U) (c : Z →* U) (q : U → B)
    (hc : Function.Injective c) (hz : ∀ z, π (c z) = 1)
    (hcent : ∀ z g, g * c z = c z * g)
    (hq : ∀ a b, q a = q b → ∃ g, g * a = b * θ g)
    (hne : ∀ i j g, π (g * x i) = π (x j * θ g) → i = j)
    (hok : ∀ i, noObstruction π θ (x i)) :
    Function.Injective (fun p : Z × I => q (c p.1 * x p.2)) := by
  rintro ⟨z, i⟩ ⟨w, j⟩ h
  obtain ⟨g, hg⟩ := hq _ _ h
  change g * (c z * x i) = c w * x j * θ g at hg
  rw [← mul_assoc, hcent, mul_assoc, mul_assoc (c w)] at hg
  have hv := congrArg π hg
  rw [map_mul, hz, one_mul, map_mul π (c w), hz, one_mul] at hv
  obtain rfl := hne i j g hv
  rw [hok i g hv] at hg
  exact Prod.ext (hc (mul_right_cancel hg)) rfl

end QV.Plancherel
