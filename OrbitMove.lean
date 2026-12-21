import Weyl
import PeriodOrbit

/-! Moving finite Whittaker vectors for the two opposite phases on a unit orbit. -/
noncomputable section
open Matrix (mul_apply)
open QV.Angular.Weyl
namespace QV.Period
variable {K : Type*} [Field K]

theorem conjugated_lower {u d : K} (hu : u ≠ 0) (hd : d ≠ 0) :
    diag u * lower ((u-1)/d) = lower ((1-u⁻¹)/d) * diag u := by
  rw [finite_shift hu]
  have : (u-1)/d/u = (1-u⁻¹)/d := by field_simp
  rw [this]

theorem transported_upper {u d : K} (hu : u ≠ 0) (hd : d ≠ 0) :
    diag u * lower ((u-1)/d) =
      upper d * lower ((u-1)/d) * scalar u * diag u⁻¹ * upper (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, diag, scalar, mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem transported_shear {u d : K} (hu : u ≠ 0) (hd : d ≠ 0) :
    lower (-((u-1)/d)) * upper (-d) * lower ((1-u⁻¹)/d) =
      scalar u * diag (u⁻¹^2) * upper (-d*u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, diag, scalar, mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem diagonal_moves_phase (t x : K) :
    diag t * upper x = upper (t*x) * diag t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, upper, mul_apply, Fin.sum_univ_two]

theorem diagonal_comp (t u : K) : diag (t*u) = diag t * diag u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, mul_apply, Fin.sum_univ_two]

theorem move_whittaker {u d : K} (hu : u ≠ 0) (hd : d ≠ 0)
    {ψ : K → ℂ} {V : M K → ℂ} (he : Equivariant ψ V)
    (hfix : ∀ g, V (g * scalar u * diag u⁻¹ * upper (-d)) = V g) (t : K) :
    V (diag (t*u) * lower ((u-1)/d)) =
      ψ (t*d) * V (diag t * lower ((u-1)/d)) := by
  rw [diagonal_comp, mul_assoc, transported_upper hu hd]
  simp only [← mul_assoc]
  rw [hfix, diagonal_moves_phase, mul_assoc, he]

theorem move_whittaker_back {u d : K} (hu : u ≠ 0) (hd : d ≠ 0)
    {V : M K → ℂ} (hfix : ∀ g, V (g * diag u) = V g) (t : K) :
    V (diag (t*u) * lower ((u-1)/d)) =
      V (diag t * lower ((1-u⁻¹)/d)) := by
  rw [diagonal_comp, mul_assoc, conjugated_lower hu hd, ← mul_assoc, hfix]

theorem lower_iwasawa {c : K} (hc : c ≠ 0) (t : K) :
    diag t * lower c * !![1/c,1;-1,0] =
      upper (t/c) * scalar c * diag (t/c^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, diag, scalar, mul_apply, Fin.sum_univ_two] <;>
    field_simp
  ring

theorem exponent_compat {b b' u v : ℂ} (h : b' * u = v * b) :
    b * v = b' * u := by rw [h, mul_comm]

theorem phase_period {b b' x y u v : ℂ} (h : b * v = b' * u)
    (he : y * v = x * u) (hv : v ≠ 0) : b' * y = b * x := by
  apply mul_right_cancel₀ hv
  rw [mul_assoc, he, ← mul_assoc, mul_right_comm b' x, ← h]
  ring

theorem period_cancel (P : ℤ) (l : ℝ) (B C E Z : ℤ → ℝ → ℂ)
    (hB : ∀ n, B (n+P) = B n) (hC : ∀ n, C (n+P) = C n)
    (h : ∀ n x, Z n x = B n (x-n*l) + C n (-x-n*l) + E n x) (n : ℤ) (x : ℝ) :
    Z n x - Z (n+P) (x+P*l) - Z (n+P) (x-P*l) + Z (n+P+P) x =
    E n x - E (n+P) (x+P*l) - E (n+P) (x-P*l) + E (n+P+P) x := by
  simp only [h, hB, hC, Int.cast_add]
  ring_nf
end QV.Period

namespace QV.Period
variable {K : Type*} [Field K]

theorem centered_transport {u t d : K} (ht : t ≠ 0) :
    diag t * lower ((1-u*t)/d) = lower ((t⁻¹-u)/d) * diag t := by
  rw [finite_shift ht]
  have : (1-u*t)/d/t = (t⁻¹-u)/d := by
    rw [div_right_comm]
    congr 1
    field_simp
  rw [this]

theorem lower_split (x y d : K) :
    lower ((x-y)/d) = lower (x/d) * lower (-y/d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two, sub_div]
  ring

theorem opposite_correlation (a b : ℂ) :
    (a-1)*(b-1) = (a*b-1) - (a-1) - (b-1) := by ring

end QV.Period
