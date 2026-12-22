import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
namespace QV.Mirror

/-! Small root generators and small coroot elements.
These are the two algebraic steps for correcting the last product
inside a chosen congruence subgroup. -/

open Matrix
variable {K : Type*} [Field K]
def upper (u : K) : Matrix (Fin 2) (Fin 2) K := !![1,u;0,1]
def lower (u : K) : Matrix (Fin 2) (Fin 2) K := !![1,0;u,1]
def cartan (a : K) : Matrix (Fin 2) (Fin 2) K := !![a,0;0,a⁻¹]

theorem four_roots (u v : K) (nz : 1 + u*v ≠ 0) :
    upper u * lower v * upper (-u/(1 + u*v)) * lower (-(1 + u*v)*v) =
    cartan (1 + u*v) := by
  let a := 1 + u*v
  have aux : upper u * lower v * upper (-u/a) = !![a,0;v,a⁻¹] := by
    have h : a ≠ 0 := nz
    have t : upper u * lower v = !![a,u;v,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upper,lower,a,Matrix.mul_apply,Fin.sum_univ_two]
    rw [t]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,Matrix.mul_apply,Fin.sum_univ_two] <;>
        field_simp <;> (try dsimp [a]) <;> ring
  change upper u * lower v * upper (-u/a) * lower (-a*v) = cartan a
  rw [aux]
  have h : a ≠ 0 := nz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower,cartan,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

theorem desired_torus (u a : K) (hu : u ≠ 0) (ha : a ≠ 0) :
    ∃ v, 1 + u*v = a ∧
      upper u * lower v * upper (-u/a) * lower (-a*v) = cartan a := by
  have d : 1 + u*((a-1)/u) = a := by field_simp; ring
  refine ⟨(a-1)/u, d, ?_⟩
  have n : 1 + u*((a-1)/u) ≠ 0 := by rw [d]; exact ha
  simpa only [d] using four_roots u ((a-1)/u) n

variable {G : Type*} [Group G]

theorem root_commutator (X : K → G) (t : G) (a : K)
    (law : ∀ x y, X x * (X y)⁻¹ = X (x-y))
    (acts : ∀ x, t * X x * t⁻¹ = X (a*x)) (ha : a - 1 ≠ 0) (z : K) :
    t * X (z/(a-1)) * t⁻¹ * (X (z/(a-1)))⁻¹ = X z := by
  rw [acts, law]
  congr 1
  field_simp

end QV.Mirror
