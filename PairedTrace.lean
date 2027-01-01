import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace QV.Paired

open Matrix IsLocalRing

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype ι] [DecidableEq ι]

/-- Trace equality on an algebra passes every relation to any
surjective realization, without an assumption on the rank in R. -/
theorem relations (f g : A →ₐ[R] Matrix ι ι R) (hg : Function.Surjective g)
    (h : ∀ a, trace (f a) = trace (g a)) {x y : A} (eq : f x = f y) :
    g x = g y := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro z
  obtain ⟨a,rfl⟩ := hg z
  rw [← map_mul, ← map_mul, ← h, ← h, map_mul, map_mul, eq]

theorem column_expansion (M : Matrix ι ι R) (j o : ι) :
    M * single j o 1 = ∑ i, (M i j) • single i o (1 : R) := by
  ext a b
  by_cases h : b = o
  · subst b
    simp [Matrix.sum_apply,Matrix.mul_single_apply_same, Matrix.single_apply]
  · simp [Matrix.sum_apply, h, Ne.symm h]

def columns (g : A →ₐ[R] Matrix ι ι R) (e : ι → A) (o : ι) : Matrix ι ι R :=
  Matrix.of fun i j => g (e j) i o

theorem intertwine (f g : A →ₐ[R] Matrix ι ι R) (hg : Function.Surjective g)
    (h : ∀ a, trace (f a) = trace (g a)) (e : ι → A) (o : ι)
    (he : ∀ j, f (e j) = single j o 1) (a : A) :
    g a * columns g e o = columns g e o * f a := by
  ext i j
  have eq : f (a * e j) = f (∑ l, f a l j • e l) := by
    simp [map_sum, map_smul, he, column_expansion]
  have q := relations f g hg h eq
  rw [map_mul,map_sum] at q
  simp only [map_smul] at q
  have r := congrArg (fun m : Matrix ι ι R => m i o) q
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at r
  simp only [Matrix.mul_apply, columns, Matrix.of_apply]
  exact r.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)

variable [IsLocalRing R]

/-- Strict equivalence for two full matrix realizations with equal traces
and equal reductions, including the case where the residue characteristic
divides the rank. Apply to the group algebra of a residual absolutely
irreducible representation after Nakayama. -/
theorem strict_equivalence (o : ι) (f g : A →ₐ[R] Matrix ι ι R)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, trace (f a) = trace (g a))
    (red : ∀ a i j, residue R (g a i j) = residue R (f a i j)) :
    ∃ P : Matrix ι ι R, IsUnit P ∧ (residue R).mapMatrix P = 1 ∧
      ∀ a, g a * P = P * f a := by
  choose e he using fun j => hf (single j o 1)
  have eq : (residue R).mapMatrix (columns g e o) = 1 := by
    ext i j
    change residue R (g (e j) i o) = _
    rw [red, he]
    simp [Matrix.single_apply, Matrix.one_apply, eq_comm]
  refine ⟨columns g e o, ?_, eq, intertwine f g hg h e o he⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, eq,
    Matrix.det_one]
  exact one_ne_zero

end QV.Paired
