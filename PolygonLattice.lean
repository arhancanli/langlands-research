import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

noncomputable section
namespace QV.Polygon

open Matrix

variable {R K I : Type} [CommRing R] [Field K] [Algebra R K]
  [Fintype I] [DecidableEq I]

theorem lattice_polynomial (A : Matrix I I K) (B : Matrix I I R)
    (P : Matrix I I K) (hp : P.det ≠ 0)
    (h : A * P = P * B.map (algebraMap R K)) :
    A.charpoly = Polynomial.map (algebraMap R K) B.charpoly := by
  rw [charpoly_eq_of_mul_eq_mul hp h, charpoly_map]

theorem coefficient_from_lattice (A : Matrix I I K) (B : Matrix I I R)
    (P : Matrix I I K) (hp : P.det ≠ 0)
    (h : A * P = P * B.map (algebraMap R K)) (n : ℕ) :
    A.charpoly.coeff n ∈ Set.range (algebraMap R K) := by
  refine ⟨B.charpoly.coeff n, ?_⟩
  rw [lattice_polynomial A B P hp h, Polynomial.coeff_map]

theorem root_integral (A : Matrix I I K) (B : Matrix I I R)
    (P : Matrix I I K) (hp : P.det ≠ 0)
    (h : A * P = P * B.map (algebraMap R K))
    (x : K) (hx : A.charpoly.IsRoot x) : IsIntegral R x := by
  refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← lattice_polynomial A B P hp h]
  exact hx

omit [Algebra R K] in
/-- A single generic change of basis identifies the characteristic
polynomial over the fraction field. Injectivity brings the equality
back to the coefficient ring, before any specialization. -/
theorem generic_polynomial (A B : Matrix I I R) (φ : R →+* K)
    (hi : Function.Injective φ) (P : Matrix I I K) (hp : P.det ≠ 0)
    (h : A.map φ * P = P * B.map φ) :
    A.charpoly = B.charpoly := by
  have e := charpoly_eq_of_mul_eq_mul hp h
  rw [charpoly_map, charpoly_map] at e
  exact Polynomial.map_injective φ hi e

end QV.Polygon
