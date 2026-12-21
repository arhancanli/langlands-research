import Weyl
import Mathlib.Analysis.Complex.Basic

/-! The two local matrix decompositions, permutation on the residue field
and Euler polynomial for the difference of the distinguished vector and mean. -/
noncomputable section
open Matrix (mul_apply)
open QV.Angular.Weyl
namespace QV.Transfer
variable {K : Type*} [Field K]

theorem ordinary {c x : K} (h : 1+c*x ≠ 0) :
    lower c * upper x = upper (x/(1+c*x)) * scalar (1+c*x) *
      diag ((1+c*x)⁻¹^2) * lower (c/(1+c*x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower,upper,scalar,diag,mul_apply,Fin.sum_univ_two,h] <;>
    field_simp [h]
  ring

theorem special {c : K} (hc : c ≠ 0) (x : K) :
    lower c * upper x = upper c⁻¹ * scalar c * diag (c⁻¹^2) *
      !![0,-1;1,(1+c*x)/c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower,upper,scalar,diag,mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem scalar_move {c : K} (hc : c ≠ 0) :
    upper c⁻¹ * scalar c * diag (c⁻¹^2) = scalar c * diag (c⁻¹^2) * upper c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,scalar,diag,mul_apply,Fin.sum_univ_two,hc]
  field_simp
theorem index_reduction {z : K} (hz : z ≠ 0) (u : K) :
    z⁻¹ / (1+u*z⁻¹) = (z+u)⁻¹ := by
  rw [show 1+u*z⁻¹ = (z+u)*z⁻¹ by rw [add_mul,mul_inv_cancel₀ hz],
      div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

theorem progression {κ d η u : K} (hκ : κ ≠ 0) (hd : d ≠ 0) (hη : η ≠ 0) :
    (u*η*d/κ)*κ/(η*d) = u := by field_simp

def euler (a b z : ℂ) := (1-a*z)*(1-b*z)

theorem factor_difference {p : ℂ} (hp : p-1 ≠ 0) (a b z : ℂ) :
    (a*b*p*z^2) - (1-p/(p-1)*euler a b z) = euler a b (p*z)/(p-1) := by
  unfold euler
  field_simp
  ring

theorem euler_ne {a b z : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hz : 1 < ‖z‖) :
    euler a b z ≠ 0 := by
  have h (x : ℂ) (hx : ‖x‖=1) : 1-x*z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hn := congrArg norm he
    rw [norm_one, norm_mul, hx, one_mul] at hn
    exact hz.ne hn
  exact mul_ne_zero (h a ha) (h b hb)

theorem local_ne {p a b z : ℂ} (hp : p-1 ≠ 0) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hz : 1 < ‖p*z‖) :
    (a*b*p*z^2) - (1-p/(p-1)*euler a b z) ≠ 0 := by
  rw [factor_difference hp]
  exact div_ne_zero (euler_ne ha hb hz) hp

end QV.Transfer
