import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp

/-! Uniform inversion of a tensor of shifted Vandermonde evaluations.
The translation may vary independently with every coordinate. -/
noncomputable section
open Matrix Set
namespace QV.Grid

def node {n : ℕ} (r : ℝ) (j : Fin n) : ℂ := (j.val : ℂ) - r

theorem node_injective {n : ℕ} (r : ℝ) : Function.Injective (node (n := n) r) := by
  intro i j h
  have h' : (i.val : ℂ) = j.val := sub_left_injective h
  exact Fin.ext (by exact_mod_cast h')

def vand (n : ℕ) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ := vandermonde (node r)

theorem vand_unit (n : ℕ) (r : ℝ) : IsUnit (vand n r).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (node_injective r))

theorem continuous_vand (n : ℕ) : Continuous (vand n) := by
  apply continuous_matrix
  intro i j
  simp only [vand, vandermonde_apply, node]
  fun_prop

theorem continuous_inverse_vand (n : ℕ) : Continuous (fun t => (vand n t)⁻¹) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hi : ContinuousAt Ring.inverse (vand n t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (vand_unit n t).ne_zero
  exact (continuousAt_matrix_inv _ hi).comp (continuous_vand n).continuousAt

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def tensor (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (ι → Fin n) (ι → Fin n) ℂ := Matrix.of fun i j => ∏ v, A v (i v) (j v)

theorem tensor_mul (A B : ι → Matrix (Fin n) (Fin n) ℂ) :
    tensor A * tensor B = tensor (fun v => A v * B v) := by
  ext i j
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply]
  rw [Fintype.prod_sum (κ := fun _ : ι => Fin n) (fun v l => A v (i v) l * B v l (j v))]
  exact Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm

omit [DecidableEq ι] in
theorem tensor_one :
    tensor (fun _ : ι => (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  ext i j
  simp only [tensor, Matrix.of_apply, Matrix.one_apply, Fintype.prod_ite_zero]
  simp [funext_iff]

def evalGrid (n : ℕ) (u : ι → ℝ) := tensor fun v => vand n (u v)
def recoverGrid (n : ℕ) (u : ι → ℝ) := tensor fun v => (vand n (u v))⁻¹

theorem evalGrid_formula (u : ι → ℝ) (p : (ι → Fin n) → ℂ) (j : ι → Fin n) :
    (evalGrid n u *ᵥ p) j =
      ∑ k, (∏ v, ((j v : ℕ) - (u v : ℂ)) ^ (k v : ℕ)) * p k := by
  simp [evalGrid, tensor, Matrix.mulVec, dotProduct, vand, vandermonde_apply, node]

theorem recover_eval (u : ι → ℝ) (p : (ι → Fin n) → ℂ) :
    recoverGrid n u *ᵥ evalGrid n u *ᵥ p = p := by
  rw [mulVec_mulVec, recoverGrid, evalGrid, tensor_mul]
  simp only [fun v => nonsing_inv_mul (vand n (u v)) (vand_unit n (u v)), tensor_one, one_mulVec]

omit [DecidableEq ι] in
theorem continuous_recover (n : ℕ) (i j : ι → Fin n) :
    Continuous (fun u : ι → ℝ => recoverGrid n u i j) := by
  unfold recoverGrid tensor
  simp only [Matrix.of_apply]
  exact continuous_finsetProd _ fun v _ =>
    ((continuous_inverse_vand n).matrix_elem (i v) (j v)).comp (continuous_apply v)

theorem uniform_grid_bound (k : ι → Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → ℝ), u ∈ Icc 0 1 → ∀ p : (ι → Fin n) → ℂ,
      ∀ B : ℝ, 0 ≤ B → (∀ j, ‖(evalGrid n u *ᵥ p) j‖ ≤ B) → ‖p k‖ ≤ C * B := by
  have hc : Continuous (fun u : ι → ℝ => ∑ j, ‖recoverGrid n u k j‖) :=
    continuous_finsetSum _ (fun j _ => (continuous_recover n k j).norm)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u hu p B hB he
  have hsum : (∑ j, ‖recoverGrid n u k j‖) ≤ max C 0 :=
    le_trans (Real.le_norm_self _) ((hC u hu).trans (le_max_left _ _))
  calc
    ‖p k‖ = ‖(recoverGrid n u *ᵥ evalGrid n u *ᵥ p) k‖ := by rw [recover_eval]
    _ ≤ ∑ j, ‖recoverGrid n u k j‖ * B := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum hB

end QV.Grid
