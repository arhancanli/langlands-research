import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Weights

open Finset Matrix
variable {k E : Type*} [Field k] [Fintype k] [Field E]

/-- The replacement minor is A + uD. A nonzero new pivot
    runs through the residue field, with its zero contribution removed. -/
theorem sum_shear (f : k → E) (D A : k) (h : D ≠ 0) (x : E) :
    ∑ u : k, f ((A + u * D) / D) * x = (∑ v, f v) * x := by
  let e : k ≃ k :=
    { toFun := fun u => (A + u * D) / D
      invFun := fun v => (v * D - A) / D
      left_inv := fun u => by
        dsimp only
        rw [div_mul_cancel₀ _ h, add_sub_cancel_left, mul_div_cancel_right₀ _ h]
      right_inv := fun v => by
        dsimp only
        rw [div_mul_cancel₀ _ h, add_sub_cancel, mul_div_cancel_right₀ _ h] }
  rw [← sum_mul]
  exact congrArg (· * x) (Equiv.sum_comp e f)

theorem shear_rule (hchar : (Fintype.card k : E) = 0)
    (f g : k → E) (D A : k) (x : E)
    (hzero : D = 0 → x = 0 ∧ ∀ u, g u = g 0)
    (hdeep : D ≠ 0 → ∀ u, g u = f ((A + u * D) / D) * x) :
    ∑ u, g u = (∑ v, f v) * x := by
  by_cases h : D = 0
  · obtain ⟨hx, hg⟩ := hzero h
    rw [sum_congr rfl (fun u _ => hg u), hx]
    simp [nsmul_eq_mul, hchar]
  · rw [sum_congr rfl (fun u _ => hdeep h u), sum_shear f _ _ h]

omit [Fintype k] in
theorem lower_factor (u : k) (hu : u ≠ 0) :
    !![(1:k), 0; u, 1] =
      !![-u⁻¹, 1; 0, u] * !![0, 1; 1, 0] * !![1, u⁻¹; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]

theorem shear_elimination (f g : k → E) (hf : f 0 = 0) (x : E)
    (hc : ∀ u, u ≠ 0 → g u = f u * x)
    (he : ∑ u, g u = (∑ u, f u) * x) : g 0 = 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : k)),
      ← Finset.sum_erase_add _ f (mem_univ (0 : k)), hf, add_zero, sum_mul,
      sum_congr (s₁ := univ.erase (0:k)) rfl (fun u hu => hc u (mem_erase.mp hu).1)] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

omit [Field k] in
/-- Left translation of the first kernel commutes with summation
    over the middle cosets, including all finite support unions. -/
theorem shear_convolution {ι : Type*} (s : Finset ι) (g : k → ι → E)
    (h r : ι → E) (c : E) (he : ∀ i ∈ s, ∑ u, g u i = c * h i) :
    ∑ u, ∑ i ∈ s, g u i * r i = c * ∑ i ∈ s, h i * r i := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul, he i hi, mul_assoc]

end QV.Weights
