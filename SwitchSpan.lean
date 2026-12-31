import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Switch

open Matrix
open scoped Kronecker

variable {k I J : Type} [Field k]

def box (S : Set (Matrix I I k)) (T : Set (Matrix J J k)) :=
  {x | ∃ a ∈ S, ∃ b ∈ T, a ⊗ₖ b = x}

theorem box_mem {S : Set (Matrix I I k)} {T : Set (Matrix J J k)}
    {x : Matrix I I k} {y : Matrix J J k}
    (hx : x ∈ Submodule.span k S) (hy : y ∈ Submodule.span k T) :
    x ⊗ₖ y ∈ Submodule.span k (box S T) := by
  let W := Submodule.span k (box S T)
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    | zero => rw [kronecker_zero]; exact W.zero_mem
    | add b c _ _ ib ic => rw [kronecker_add]; exact W.add_mem ib ic
    | smul r b _ ib => rw [kronecker_smul]; exact W.smul_mem r ib
  | zero => rw [zero_kronecker]; exact W.zero_mem
  | add a b _ _ ia ib => rw [add_kronecker]; exact W.add_mem ia ib
  | smul r a _ ia => rw [smul_kronecker]; exact W.smul_mem r ia

theorem box_full [Fintype I] [Fintype J] {S : Set (Matrix I I k)}
    {T : Set (Matrix J J k)} (hS : Submodule.span k S = ⊤)
    (hT : Submodule.span k T = ⊤) :
    Submodule.span k (box S T) = ⊤ := by
  classical
  refine top_unique ?_
  intro x _
  rw [matrix_eq_sum_single x]
  refine Submodule.sum_mem _ (fun ⟨i,u⟩ _ => Submodule.sum_mem _ (fun ⟨j,v⟩ _ => ?_))
  have h : single i j (x (i,u) (j,v)) ∈ Submodule.span k S := by rw [hS]; trivial
  have e : single u v (1:k) ∈ Submodule.span k T := by rw [hT]; trivial
  simpa only [single_kronecker_single, mul_one] using box_mem h e

/-- Four operators supplied by a two-dimensional dihedral induction. -/
def four (u v : k) : Set (Matrix (Fin 2) (Fin 2) k) :=
  {!![1,0;0,1], !![u,0;0,v], !![0,1;1,0], !![0,u;v,0]}

theorem four_decomposition {u v : k} (hne : u ≠ v) (x : Matrix (Fin 2) (Fin 2) k) :
    x =
    ((u*x 1 1 - v*x 0 0)/(u-v)) • !![1,0;0,1] +
    ((x 0 0 - x 1 1)/(u-v)) • !![u,0;0,v] +
    ((u*x 1 0 - v*x 0 1)/(u-v)) • !![0,1;1,0] +
    ((x 0 1 - x 1 0)/(u-v)) • !![0,u;v,0] := by
  have hh := sub_ne_zero.mpr hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem four_full {u v : k} (hne : u ≠ v) : Submodule.span k (four u v) = ⊤ := by
  refine top_unique ?_
  intro x _
  rw [four_decomposition hne x]
  let W := Submodule.span k (four u v)
  refine W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ ?_) (W.smul_mem _ ?_))
    (W.smul_mem _ ?_)) (W.smul_mem _ ?_)
  all_goals apply Submodule.subset_span; simp [four]

theorem double_full [Fintype I] {S : Set (Matrix I I k)}
    (hS : Submodule.span k S = ⊤) {u v : k} (hne : u ≠ v) :
    Submodule.span k (box S (four u v)) = ⊤ :=
  box_full hS (four_full hne)

end QV.Switch
