import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Rim

/-! The row-sum test uses the order of quantifiers in the Cantor
capacity game. The uniform response works for every starting vector. -/

open Finset
variable {I : Type*} [Fintype I] [Nonempty I]
    (G : I → I → ℝ)

omit [Nonempty I] in
theorem average_reply (s : I → ℝ) :
    (∑ i, ∑ j, s i * G i j * (Fintype.card I : ℝ)⁻¹) =
      (∑ i, s i * ∑ j, G i j) * (Fintype.card I : ℝ)⁻¹ := by
  simp_rw [mul_sum, sum_mul]

theorem probability_constant :
    ∑ _i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
  have h : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [h.ne']

theorem negative_game (row : ∀ i, ∑ j, G i j ≤ -1)
    (s : I → ℝ) (h : ∀ i, 0 ≤ s i) (mass : ∑ i, s i = 1) :
    ∃ r : I → ℝ, (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧
      (∑ i, ∑ j, s i * G i j * r j) ≤ -(Fintype.card I : ℝ)⁻¹ := by
  refine ⟨fun _ => _, fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),
    probability_constant, ?_⟩
  rw [average_reply]
  have a : (∑ i, s i * ∑ j, G i j) ≤ -1 := calc
    _ ≤ ∑ i, s i * (-1) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (row i) (h i)
    _ = -1 := by rw [← sum_mul, mass, one_mul]
  simpa using mul_le_mul_of_nonneg_right a
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card I)))

omit [Nonempty I] in
theorem row_from_diagonal [DecidableEq I] (B : I → I → ℝ)
    (hoff : ∀ i j, i ≠ j → G i j ≤ B i j)
    (hd : ∀ i, G i i ≤ -1 - ∑ j ∈ univ.erase i, B i j) :
    ∀ i, ∑ j, G i j ≤ -1 := by
  intro i
  rw [← add_sum_erase _ (G i) (mem_univ i)]
  have a : ∑ j ∈ univ.erase i, G i j ≤ ∑ j ∈ univ.erase i, B i j :=
    sum_le_sum fun j hj => hoff i j (ne_of_mem_erase hj).symm
  linarith [hd i]

omit [Fintype I] [Nonempty I] in
/-- A pole has a large negative term at one prolongation. At all the
other places it suffices that the variation of the diagonal is bounded
above. The choice of the useful prolongation can depend on the pole. -/
theorem one_place {V : Type*} [Fintype V] (A D : V → I → ℝ) (i : I)
    (w : V) (t : ℝ) (h : ∀ v, A v i ≤ D v i)
    (hw : A w i ≤ D w i - t) :
    ∑ v, A v i ≤ (∑ v, D v i) - t := by
  classical
  rw [← add_sum_erase _ (fun v => A v i) (mem_univ w),
      ← add_sum_erase _ (fun v => D v i) (mem_univ w)]
  have hx : ∑ v ∈ univ.erase w, A v i ≤ ∑ v ∈ univ.erase w, D v i :=
    sum_le_sum fun v _ => h v
  linarith

/-- In the unit-coordinate interval the diagonal constant has the
sum of a fixed term and log of the interval scale as an upper bound. -/
theorem interval_energy (c r u : ℝ) (hc : 0 < c) (hr : 0 < r) (hu : 0 < u) :
    -Real.log (c * u / r) = Real.log r - Real.log c - Real.log u := by
  rw [Real.log_div (mul_pos hc hu).ne' hr.ne', Real.log_mul hc.ne' hu.ne']
  ring

end QV.Rim
