import FlagSplit
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Finset.Max

/-! No requirement that an index set be identified with a particular
finite ordinal. Grade functions can have ties. -/
noncomputable section
open Matrix Finset
namespace QV.Flags

variable {I J R : Type*} [CommRing R] [Fintype I]

theorem grade_induction (i : I → ℕ) (P : I → Prop)
    (step : ∀ a, (∀ b, i a < i b → P b) → P a) : ∀ a, P a := by
  classical
  intro a
  by_contra h
  obtain ⟨b,hb,hm⟩ := (univ.filter (fun c => ¬ P c)).exists_max_image i
    ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply (mem_filter.mp hb).2
  apply step b
  intro c hc
  by_contra h'
  exact hc.not_ge (hm c (mem_filter.mpr ⟨mem_univ _,h'⟩))

variable [DecidableEq I] {i : I → ℕ} {A : Matrix I I R}

theorem power_depth (h : raises i i A) (d : ℕ) (a b : I) (hab : i b < i a + d) :
    (A^d) a b = 0 := by
  induction d generalizing a b with
  | zero =>
    have hn : a ≠ b := by intro he; rw [he] at hab; omega
    simp [hn]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    by_cases hc : i c < i a + d
    · rw [ih _ _ hc, zero_mul]
    · rw [h c b (by omega), mul_zero]

theorem raises_nilpotent (h : raises i i A) : IsNilpotent A := by
  refine ⟨univ.sup i + 1, ?_⟩
  ext a b
  have hb : i b ≤ univ.sup i := le_sup (s := univ) (f := i) (mem_univ b)
  exact power_depth h _ a b (by omega)

theorem det_unit (h : raises i i A) : IsUnit (1 + A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (raises_nilpotent h).isUnit_one_add

theorem solve_raises (h : raises i i A) {j : J → ℕ} {X : Matrix I J R}
    (hh : raises i j ((1 + A) * X)) : raises i j X := by
  rw [Matrix.add_mul, Matrix.one_mul] at hh
  refine grade_induction i (fun a => ∀ b, j b ≤ i a → X a b = 0) ?_
  intro a ih b hab
  have hz : (A * X) a b = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    rcases le_or_gt (i c) (i a) with hc|hc
    · rw [h a c hc,zero_mul]
    · rw [ih c hc b (by omega),mul_zero]
  have h0 := hh a b hab
  rwa [Matrix.add_apply,hz,add_zero] at h0

theorem solve_inverse (h : raises i i A) {j : J → ℕ} {X : Matrix I J R}
    (hh : raises i j X) : raises i j ((1 + A)⁻¹ * X) := by
  apply solve_raises h
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (det_unit h),Matrix.one_mul]

theorem split_graded (h : raises i i A) {j : J → ℕ} {Y : Matrix J I R}
    (hy : raises j i Y) :
    Set.BijOn (fun x : Matrix J J R × Matrix I J R => (x.1 + Y * x.2, (1 + A) * x.2))
      {x | raises j j x.1 ∧ raises i j x.2}
      {x | raises j j x.1 ∧ raises i j x.2} := by
  have u := det_unit h
  refine ⟨?_, (split_bijection _ _ _ (mul_nonsing_inv _ u)
    (nonsing_inv_mul _ u)).1.injOn, ?_⟩
  · intro x hx
    exact ⟨raises_add hx.1 (raises_mul hy hx.2).raises, unitriangular_preserves h hx.2⟩
  · rintro ⟨B,X⟩ ⟨hB,hX⟩
    let Z := (1 + A)⁻¹ * X
    have hz : raises i j Z := solve_inverse h hX
    refine ⟨(B-Y*Z,Z),⟨raises_sub hB (raises_mul hy hz).raises,hz⟩,?_⟩
    simp only [Z,sub_add_cancel,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u, Matrix.one_mul]

end QV.Flags
