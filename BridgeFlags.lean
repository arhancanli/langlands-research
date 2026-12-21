import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Trace test on the two halves of a graded subspace, and signed determinant
classes of isotropic sums of pairwise inequivalent simple summands. -/
noncomputable section
namespace QV.Bridge
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {I : Type*} [Fintype I] (A D : I → Submodule K V) (wt : I → ℕ)

def traceWeight : ℤ :=
  ∑ i, (wt i : ℤ) * ((finrank K (D i) : ℤ) - finrank K (A i))

theorem raise_bound (u : ∀ i, A i →ₗ[K] D i)
    (hu : ∀ i, Function.Injective (u i)) :
    0 ≤ traceWeight A D wt := by
  apply sum_nonneg
  intro i _
  have h := LinearMap.finrank_le_finrank_of_injective (hu i)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

theorem raise_onto (u : ∀ i, A i →ₗ[K] D i) (hw : ∀ i, 0 < wt i)
    (hu : ∀ i, Function.Injective (u i)) (hz : traceWeight A D wt = 0) :
    ∀ i, Function.Surjective (u i) := by
  have hn : ∀ i, 0 ≤ (wt i : ℤ) * ((finrank K (D i) : ℤ) - finrank K (A i)) := by
    intro i
    have h := LinearMap.finrank_le_finrank_of_injective (hu i)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (mem_univ _)
  have hp : 0 < (wt i : ℤ) := by exact_mod_cast hw i
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hp.ne')
  have heq : finrank K (A i) = finrank K (D i) := by exact_mod_cast hd.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp (hu i)

theorem strict_raise (u : ∀ i, A i →ₗ[K] D i) (hw : ∀ i, 0 < wt i)
    (hu : ∀ i, Function.Injective (u i)) (hx : ∃ i, ¬ Function.Surjective (u i)) :
    0 < traceWeight A D wt := by
  refine lt_of_le_of_ne (raise_bound A D wt u hu) ?_
  obtain ⟨i,h⟩ := hx
  exact fun he => h (raise_onto A D wt u hw hu he.symm i)

variable {G : Type*} [AddCommGroup G]
variable (a : I → G) (dim : I → ℤ)

/-- Independence of the classes on finite lists of signed multiplicities. -/
def classIndependent : Prop :=
  Function.Injective (fun n : I → ℤ => ∑ i, n i • a i)

theorem nonempty_signed (ha : classIndependent a) (ε : I → ℤ)
    (hp : ∀ i, 0 < dim i) (hs : ∃ i, ε i ≠ 0) :
    (∑ i, (ε i * dim i) • a i) ≠ 0 := by
  intro h
  have hh : (fun i => ε i * dim i) = fun _ => (0 : ℤ) :=
    ha (by simpa using h)
  obtain ⟨i,hi⟩ := hs
  exact mul_ne_zero hi (hp i).ne' (congrFun hh i)

theorem no_partial [DecidableEq I] (ha : classIndependent a)
    (ε : I → ℤ) (i : I) (n : ℤ) (hn : 0 < n) (hl : n < dim i) :
    (∑ j, (ε j * dim j) • a j) ≠ n • a i := by
  intro he
  have h : (fun j => ε j * dim j) = fun j => if j = i then n else 0 := by
    apply ha
    change (∑ j, (ε j * dim j) • a j) =
      ∑ j, (if j = i then n else 0) • a j
    rw [he, sum_eq_single i]
    · simp
    · intro j _ hij
      simp [hij]
    · simp
  have hh : ε i * dim i = n := by simpa using congrFun h i
  have hd : 0 < dim i := lt_trans hn hl
  by_cases hε : ε i ≤ 0
  · have hle := mul_nonpos_of_nonpos_of_nonneg hε hd.le
    linarith
  · have hge : (1 : ℤ) ≤ ε i := by omega
    have hle := mul_le_mul_of_nonneg_right hge hd.le
    linarith

end QV.Bridge
end
