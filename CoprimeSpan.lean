import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Span.Defs

namespace QV.Coprime
open Matrix
open scoped Kronecker

variable {k I J : Type*} [Field k]

theorem products_mem (S : Set (Matrix I I k)) (T : Set (Matrix J J k))
    (W : Submodule k (Matrix (I × J) (I × J) k))
    (h : ∀ X ∈ S, ∀ Y ∈ T, X ⊗ₖ Y ∈ W)
    {X : Matrix I I k} {Y : Matrix J J k}
    (hx : X ∈ Submodule.span k S) (hy : Y ∈ Submodule.span k T) :
    X ⊗ₖ Y ∈ W := by
  induction hx using Submodule.span_induction with
  | mem A ha =>
    induction hy using Submodule.span_induction with
    | mem B hb => exact h A ha B hb
    | zero => rw [kronecker_zero]; exact W.zero_mem
    | add U V _ _ hu hv => rw [kronecker_add]; exact W.add_mem hu hv
    | smul r A _ ha => rw [kronecker_smul]; exact W.smul_mem r ha
  | zero => rw [zero_kronecker]; exact W.zero_mem
  | add U V _ _ hu hv => rw [add_kronecker]; exact W.add_mem hu hv
  | smul r A _ ha => rw [smul_kronecker]; exact W.smul_mem r ha

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem span_units (W : Submodule k (Matrix I I k))
    (h : ∀ i j, single i j (1 : k) ∈ W) : W = ⊤ := by
  apply top_unique
  intro X _
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  simpa using W.smul_mem (X i j) (h i j)

/-- When all pairs of tested projectors occur, the product tests
span every matrix, in any characteristic. -/
theorem projector_span (S : Set (Matrix I I k)) (T : Set (Matrix J J k))
    (hs : Submodule.span k S = ⊤) (ht : Submodule.span k T = ⊤)
    (L : Set (Matrix (I × J) (I × J) k))
    (h : ∀ X ∈ S, ∀ Y ∈ T, X ⊗ₖ Y ∈ L) :
    Submodule.span k L = ⊤ := by
  apply span_units
  rintro ⟨i,j⟩ ⟨i',j'⟩
  have a : single i i' (1 : k) ∈ Submodule.span k S := by rw [hs]; exact Submodule.mem_top
  have b : single j j' (1 : k) ∈ Submodule.span k T := by rw [ht]; exact Submodule.mem_top
  have H := products_mem S T (Submodule.span k L)
    (fun X x Y y => Submodule.subset_span (h X x Y y)) a b
  simpa only [single_kronecker_single, mul_one] using H

end QV.Coprime
