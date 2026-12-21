import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The moving plane of the restricted half-rank proof.
The block indexed by J can have any number of rows. The precision in
each row is individual, so that one matrix handles all remaining grades. -/
noncomputable section
open Matrix IsLocalRing
namespace QV.Flags

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def nearId [IsLocalRing R] (A : Matrix I I R) (d : ℕ) : Prop :=
  ∀ i j, A i j - (1 : Matrix I I R) i j ∈ maximalIdeal R ^ d

theorem reduce_id [IsLocalRing R] {A : Matrix I I R} {d : ℕ}
    (hd : d ≠ 0) (hA : nearId A d) :
    (residue R).mapMatrix A = 1 := by
  rw [← map_one ((residue R).mapMatrix : Matrix I I R →+* _) ]
  ext i j
  change residue R (A i j) = residue R ((1 : Matrix I I R) i j)
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact Ideal.pow_le_self hd (hA i j)

theorem lead_unit [IsLocalRing R] {A : Matrix I I R} {d : ℕ}
    (hd : d ≠ 0) (hA : nearId A d) : IsUnit A.det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, reduce_id hd hA, det_one]
  exact one_ne_zero

def slope (A : Matrix I I R) (T : Matrix J I R) := T * A⁻¹

theorem slope_mul (A : Matrix I I R) (T : Matrix J I R) (h : IsUnit A.det) :
    slope A T * A = T := by
  rw [slope, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]

theorem slope_unique (A : Matrix I I R) (T C : Matrix J I R)
    (h : IsUnit A.det) (hC : C * A = T) : C = slope A T := by
  rw [slope, ← hC, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]

theorem slope_depth (A : Matrix I I R) (T : Matrix J I R) (L : J → Ideal R)
    (h : ∀ j i, T j i ∈ L j) : ∀ j i, slope A T j i ∈ L j := by
  intro j i
  rw [slope, Matrix.mul_apply]
  exact sum_mem fun k _ => (L j).mul_mem_right _ (h j k)

variable [Fintype J]

theorem cancel_graph (A : Matrix I I R) (T : Matrix J I R) (h : IsUnit A.det)
    (X : Matrix I I R) (Y : Matrix I J R) :
    X * A + Y * T = (X + Y * slope A T) * A := by
  rw [Matrix.add_mul, Matrix.mul_assoc, slope_mul A T h]

theorem graph_kernel (A : Matrix I I R) (T : Matrix J I R) (h : IsUnit A.det)
    (X : Matrix I I R) (Y : Matrix I J R) :
    X * A + Y * T = 0 ↔ X + Y * slope A T = 0 := by
  rw [cancel_graph A T h X Y]
  constructor
  · intro hh
    have ee := congrArg (fun U : Matrix I I R => U * A⁻¹) hh
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one, Matrix.zero_mul] using ee
  · intro hh
    rw [hh,Matrix.zero_mul]

theorem graph_trace (A : Matrix I I R) (T : Matrix J I R) (h : IsUnit A.det)
    (X : Matrix I I R) (Y : Matrix I J R) (hk : X + Y * slope A T = 0) :
    trace (A * X) + trace (T * Y) = 0 := by
  rw [trace_mul_comm, trace_mul_comm T, ← trace_add, (graph_kernel A T h X Y).mpr hk,
    trace_zero]

theorem moving_plane [IsLocalRing R] {d : ℕ} {A : Matrix I I R}
    (T : Matrix J I R) (p : J → ℕ) (hd : 0 < d) (ha : nearId A d)
    (ht : ∀ j i, T j i ∈ maximalIdeal R ^ ((p j + 1) * d)) :
    ∃ C : Matrix J I R, C * A = T ∧
      (∀ j i, C j i ∈ maximalIdeal R ^ ((p j + 1) * d)) ∧
      ∀ (X : Matrix I I R) (Y : Matrix I J R), X + Y * C = 0 →
        trace (A * X) + trace (T * Y) = 0 := by
  have h := lead_unit hd.ne' ha
  exact ⟨slope A T, slope_mul A T h, slope_depth _ _ _ ht, graph_trace A T h⟩

end QV.Flags
