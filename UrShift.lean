import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic

/-! Removing the degree cocharacter after choosing an equivariant
SL₂. The group identities hold before any choice of representation. -/
namespace QV.Unramified
variable {W S G : Type*} [Group W] [Group S] [Group G]

def compatible (σ : W →* G) (φ : S →* G) (t : W →* S) : Prop :=
  ∀ w x, σ w * φ x * (σ w)⁻¹ = φ (t w * x * (t w)⁻¹)

def commutes (τ : W →* G) (φ : S →* G) : Prop :=
  ∀ w x, τ w * φ x = φ x * τ w

variable {σ τ : W →* G} {φ : S →* G} {t : W →* S}

theorem peel_commutes (h : compatible σ φ t) (w : W) (x : S) :
    ((φ (t w))⁻¹ * σ w) * φ x = φ x * ((φ (t w))⁻¹ * σ w) := by
  have he := congrArg (fun u => (φ (t w))⁻¹ * u * σ w) (h w x)
  simp only [map_mul, map_inv, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel, one_mul] at he
  simpa only [mul_assoc] using he

def peel (h : compatible σ φ t) : W →* G where
  toFun w := (φ (t w))⁻¹ * σ w
  map_one' := by simp
  map_mul' a b := by
    have he := peel_commutes h a ((t b)⁻¹)
    rw [map_inv] at he
    rw [map_mul, map_mul, map_mul, mul_inv_rev]
    simp only [← mul_assoc, he]

theorem peeled_pair (h : compatible σ φ t) :
    commutes (peel h) φ ∧ ∀ w, σ w = φ (t w) * peel h w := by
  exact ⟨peel_commutes h, fun w => (mul_inv_cancel_left _ _).symm⟩

theorem shifted_equivariance (h : commutes τ φ)
    (he : ∀ w, σ w = φ (t w) * τ w) : compatible σ φ t := by
  intro w x
  rw [he, mul_inv_rev, map_mul, map_mul, map_inv, mul_assoc (φ _) (τ w) (φ x), h w x]
  simp [← mul_assoc]

theorem unique_factor (h : compatible σ φ t)
    (he : ∀ w, σ w = φ (t w) * τ w) : τ = peel h := by
  ext w
  change τ w = (φ (t w))⁻¹ * σ w
  rw [he, inv_mul_cancel_left]

end QV.Unramified
