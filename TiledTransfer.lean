import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Tiled

/-! Arithmetic of transfer, determinant and simultaneous scalar.
The abelian target models the scalar matrices. The source of the two
representations need not be abelian. -/

variable {H : Type*} [CommGroup H]

theorem paired_scalars {D : Type*} [Group D] {A : Type*} [Monoid A]
    (c : D ≃* D) (hc : Function.Involutive c)
    (ρ : D →* A) (ι : H →* A) (g : D) (a b : H)
    (hg : ρ g = ι a) (hb : ρ (c g) = ι b) :
    ρ (g * c g) = ι (a*b) ∧ ρ (c (g * c g)) = ι (a*b) := by
  constructor
  · rw [map_mul, hg, hb, map_mul]
  · rw [map_mul, hc g, map_mul, hb, hg, mul_comm a b, map_mul]

theorem order_from_restriction {D : Type*} [Group D]
    (δ : D →* H) (g : D) (m d : ℕ)
    (hr : δ (g^2)^m = 1) (hd : 2*m ∣ d) : δ g ^ d = 1 := by
  rcases hd with ⟨k,rfl⟩
  rw [pow_mul, pow_mul, ← map_pow, hr, one_pow]

theorem transfer_one {D : Type*} [Group D] (c : D ≃* D)
    (η : D →* H) (v : D) (h : c v = v) : η v / η (c v) = 1 := by
  rw [h, div_self']

theorem half_twist (A b x : H) (d n w : ℤ)
    (ha : (A / x^(n*w))^d = 1)
    (hb : b^(2:ℤ) = x^(2*n*d-1-w)) :
    A^d * b^(2*n*d) = x^(n*d*(2*n*d-1)) := by
  rw [div_zpow, div_eq_one, ← zpow_mul] at ha
  rw [ha, mul_assoc (2:ℤ) n d, zpow_mul b, hb, ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem multiplier (b x : H) (w m : ℤ) (hb : b^(2:ℤ) = x^(m-1-w)) :
    x^w * (b*b) = x^(m-1) := by
  rw [← sq, ← zpow_natCast, show ((2:ℕ) : ℤ) = 2 from rfl, hb,
      ← zpow_add, add_sub_cancel]

end QV.Tiled
