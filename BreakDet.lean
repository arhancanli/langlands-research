import BreakAction
import Mathlib.Tactic.FinCases

noncomputable section
namespace QV.Breaks
open AddChar ZMod

theorem rot_sum : rot 0 + rot 1 + rot 2 = 0 := by decide
theorem rot_square_sum : rot 0 ^ 2 + rot 1 ^ 2 + rot 2 ^ 2 = 0 := by decide

theorem phase_sum (e : k) (g : Cubic) :
    phase e g 0 + phase e g 1 + phase e g 2 = 0 := by
  unfold phase
  linear_combination 3*g.y*rot_square_sum + 3*e*g.x*rot_sum

theorem det_cyclic (d : I₃ → ℂ) (t : I₃) :
    (Matrix.of fun i j => d i * (if i + t = j then (1:ℂ) else 0)).det = d 0 * d 1 * d 2 := by
  rw [Matrix.det_fin_three]
  fin_cases t <;> norm_num [Fin.reduceFinMk]

theorem determinant_one (e : k) (g : Cubic) : LinearMap.det (rep e g) = 1 := by
  have eq : LinearMap.toMatrix' (rep e g) =
      Matrix.of (fun i j => stdAddChar (phase e g i) *
        if i + g.t = j then (1:ℂ) else 0) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply,rep_apply,Pi.single_apply,Matrix.of_apply]
  rw [← LinearMap.det_toMatrix',eq,det_cyclic (fun i => stdAddChar (phase e g i)) g.t,
    ← map_add_eq_mul, ← map_add_eq_mul, phase_sum, map_zero_eq_one]

end QV.Breaks
