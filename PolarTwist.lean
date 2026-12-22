import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace QV.Polar

open Module Representation
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} [ρ.IsIrreducible]
  {f : V →ₗ[k] V} {c : G → k}

theorem twist_invertible (hf : f ≠ 0) (h : ∀ g, ρ.linHom ρ g f = c g • f) : IsUnit f := by
  let N : Subrepresentation ρ :=
    { toSubmodule := f.ker
      apply_mem_toSubmodule := by
        intro g v hv
        change f v = 0 at hv
        have e := LinearMap.congr_fun (h g⁻¹) v
        rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, inv_inv,
          LinearMap.smul_apply, hv, smul_zero] at e
        rw [LinearMap.mem_ker, ← ρ.self_inv_apply g (f (ρ g v)), e, map_zero] }
  rcases IsSimpleOrder.eq_bot_or_eq_top N with he|he
  · exact (LinearMap.isUnit_iff_ker_eq_bot f).mpr
      (congrArg Subrepresentation.toSubmodule he)
  · exact False.elim (hf (LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule he)))

theorem twist_order (hf : f ≠ 0) (h : ∀ g, ρ.linHom ρ g f = c g • f) (g : G) :
    c g ^ finrank k V = 1 := by
  have det : LinearMap.det f ≠ 0 :=
    isUnit_iff_ne_zero.mp ((twist_invertible hf h).map LinearMap.det)
  have eq := congrArg LinearMap.det (h g)
  have e : LinearMap.det (ρ g) * LinearMap.det (ρ g⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [linHom_apply, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_smul,
    mul_left_comm, e, mul_one] at eq
  exact mul_right_cancel₀ det (eq.symm.trans (one_mul _).symm)

end QV.Polar
