import PairedDense
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
namespace QV.Paired
open Matrix IsLocalRing

variable {R ι G : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] [Group G]

omit [IsLocalRing R] in
theorem group_traces (f g : MonoidAlgebra R G →ₐ[R] Matrix ι ι R)
    (h : ∀ x, trace (f (MonoidAlgebra.of R G x)) = trace (g (MonoidAlgebra.of R G x)))
    (a : MonoidAlgebra R G) : trace (f a) = trace (g a) := by
  induction a using MonoidAlgebra.induction_on with
  | of x => exact h x
  | add x y hx hy => rw [map_add,map_add,trace_add,trace_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,trace_smul,trace_smul,hx]

theorem group_reduction (f g : MonoidAlgebra R G →ₐ[R] Matrix ι ι R)
    (h : ∀ x i j, residue R (g (MonoidAlgebra.of R G x) i j) =
      residue R (f (MonoidAlgebra.of R G x) i j))
    (a : MonoidAlgebra R G) :
    (residue R).mapMatrix (g a) = (residue R).mapMatrix (f a) := by
  ext i j
  change residue R (g a i j) = residue R (f a i j)
  induction a using MonoidAlgebra.induction_on with
  | of x => exact h x i j
  | add x y hx hy => simp only [map_add, Matrix.add_apply,hx,hy]
  | smul c x hx => simp only [map_smul, Matrix.smul_apply,smul_eq_mul,map_mul,hx]

/-- Full residual span and the data on group elements suffice.
No semisimplicity of the coefficient ring is required. -/
theorem group_strict (o : ι) (f g : MonoidAlgebra R G →ₐ[R] Matrix ι ι R)
    (full : Function.Surjective (fun a => (residue R).mapMatrix (f a)))
    (traces : ∀ x, trace (f (MonoidAlgebra.of R G x)) = trace (g (MonoidAlgebra.of R G x)))
    (same : ∀ x i j, residue R (g (MonoidAlgebra.of R G x) i j) =
      residue R (f (MonoidAlgebra.of R G x) i j)) :
    ∃ P : Matrix ι ι R, IsUnit P ∧ (residue R).mapMatrix P = 1 ∧
      ∀ x, g (MonoidAlgebra.of R G x) * P = P * f (MonoidAlgebra.of R G x) := by
  obtain ⟨P,hP,hr,e⟩ := traces_determine o f g full
    (group_traces f g traces) (group_reduction f g same)
  exact ⟨P,hP,hr,fun x => e (MonoidAlgebra.of R G x)⟩

end QV.Paired
