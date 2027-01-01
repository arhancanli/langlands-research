import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
namespace QV.Paired

open Matrix

variable {k : Type*} [Field k]

def up (a : k) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp [det_fin_two])

def swap (k : Type*) [Field k] : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])

def cross (b : k) (hb : b ≠ 0) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![-b⁻¹, 0; 0, b] (by simp [det_fin_two,hb])

theorem closed_cell (a : k) : up a * swap k * (up 0 * swap k) = up a := by
  apply Units.ext
  change (!![1,a;0,1] * !![0,1;1,0]) * (!![1,0;0,1] * !![0,1;1,0]) = !![1,a;0,1]
  simp

def reindex (b : k) (hb : b ≠ 0) : Equiv.Perm k :=
  (Equiv.mulRight₀ (-(b*b)) (neg_ne_zero.mpr (mul_ne_zero hb hb))).trans
    (Equiv.addRight (-b))

/-- Bruhat reduction with the exact torus factor and a permutation of
the upper entries. No choice of a square root in the residue field. -/
theorem open_cell (a b : k) (hb : b ≠ 0) :
    up a * swap k * (up b * swap k) =
    cross b hb * (up (reindex b hb a) * swap k) * up b⁻¹ := by
  apply Units.ext
  change (!![1,a;0,1] * !![0,1;1,0]) * (!![1,b;0,1] * !![0,1;1,0]) =
    !![-b⁻¹,0;0,b] * (!![1,a * -(b*b) + -b;0,1] * !![0,1;1,0]) * !![1,b⁻¹;0,1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

end QV.Paired
