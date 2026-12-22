import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

noncomputable section
namespace QV.Homogeneous

/- Functions on a regular cyclic orbit modulo the constant functions.
Use u(1)=0 to represent the quotient. The calculation works over
any commutative group and commutes with all linear maps. -/
variable {G F V W : Type*} [CommGroup G] [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

def reducedEigen (χ : G →* F) (u : G → V) :=
  u 1 = 0 ∧ ∀ g x, u (g * x) - u g = χ g • u x

def embed (χ : G →* F) (v : V) (g : G) := (χ g - 1) • v

def extract (χ : G →* F) (a : G) (u : G → V) := (χ a - 1)⁻¹ • u a

theorem embed_eigen (χ : G →* F) (v : V) : reducedEigen χ (embed χ v) := by
  constructor
  · simp [embed]
  intro g x
  rw [embed,embed,embed, ← sub_smul,map_mul,smul_smul,mul_sub,mul_one]
  rw [sub_sub_sub_cancel_right]

theorem square_relation {χ : G →* F} {u : G → V}
    (h : reducedEigen χ u) (g x : G) :
    (χ g - 1) • u x = (χ x - 1) • u g := by
  rw [sub_smul,sub_smul,one_smul,one_smul, ← h.2, ← h.2,mul_comm g x,sub_right_comm]

theorem extract_embed {χ : G →* F} {a : G} (ha : χ a ≠ 1) (v : V) :
    extract χ a (embed χ v) = v := by
  rw [extract,embed, smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ha),one_smul]

theorem embed_extract {χ : G →* F} {a : G} (ha : χ a ≠ 1) {u : G → V}
    (h : reducedEigen χ u) : embed χ (extract χ a u) = u := by
  funext g
  rw [embed,extract,smul_comm,square_relation h g a,smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr ha),one_smul]

theorem reduced_equivalence {χ : G →* F} {a : G} (ha : χ a ≠ 1) :
    Nonempty (V ≃ {u : G → V // reducedEigen χ u}) := by
  refine ⟨⟨fun v => ⟨embed χ v, embed_eigen χ v⟩,fun u => extract χ a u.val,
    extract_embed ha, ?_⟩⟩
  intro u
  exact Subtype.ext (embed_extract ha u.property)

theorem natural_embed (χ : G →* F) (f : V →ₗ[F] W) (v : V) :
    f ∘ embed χ v = embed χ (f v) := by
  funext x
  simp [embed]

theorem natural_extract (χ : G →* F) (a : G) (f : V →ₗ[F] W) (u : G → V) :
    f (extract χ a u) = extract χ a (f ∘ u) := by simp [extract]

theorem trivial_character_absent {χ : G →* F} {a : G} (ha : χ a ≠ 1)
    {v : V} (h : χ a • v = v) : v = 0 := by
  have e : (χ a - 1) • v = 0 := by rw [sub_smul,one_smul,h,sub_self]
  calc
    v = (χ a - 1)⁻¹ • ((χ a - 1) • v) := by
      rw [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ha),one_smul]
    _ = 0 := by rw [e,smul_zero]

end QV.Homogeneous
