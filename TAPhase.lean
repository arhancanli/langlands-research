import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Countably many local coincidences of block phases are null on the
weighted determinant kernel, including when that kernel is disconnected. -/
noncomputable section
open Finset MeasureTheory
namespace QV.TypeA

variable {A : Type*} [AddCommGroup A] {I : Type*} [Fintype I]

def determinant (n : I → ℕ) : (I → A) →+ A where
  toFun z := ∑ i, n i • z i
  map_zero' := by simp
  map_add' x y := by simp [smul_add,sum_add_distrib]

def diff (n : I → ℕ) (a b : I) (d : ℕ) :
    (determinant (A := A) n).ker →+ A where
  toFun z := d • (z.1 a - z.1 b)
  map_zero' := by simp
  map_add' x y := by simp [add_sub_add_comm,smul_add]

theorem two_places [DecidableEq I] (n : I → ℕ) (a b : I) (t : A) :
    (fun i => (if i = a then n b • t else 0) - (if i = b then n a • t else 0)) ∈
      (determinant n).ker := by
  change ∑ i, n i • ((if i = a then n b • t else 0) -
      (if i = b then n a • t else 0)) = 0
  simp only [smul_sub,sum_sub_distrib,smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true]
  exact sub_eq_zero.mpr (smul_comm (n a) (n b) t)

theorem diff_surj (hdiv : ∀ k : ℕ, 0 < k → Function.Surjective (fun t : A => k • t))
    {n : I → ℕ} (hn : ∀ i, 0 < n i) {a b : I} (h : a ≠ b) {d : ℕ} (hd : 0 < d) :
    Function.Surjective (diff (A := A) n a b d) := by
  classical
  intro u
  obtain ⟨t,ht⟩ := hdiv (d * (n b + n a)) (Nat.mul_pos hd (Nat.add_pos_left (hn b) _)) u
  refine ⟨⟨_,two_places n a b t⟩,?_⟩
  simpa [diff,h,h.symm,add_smul,mul_smul] using ht

variable {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Uncountable A]

theorem phase_null (μ : Measure G) [SFinite μ] [Measure.IsAddLeftInvariant μ]
    [MeasurableAdd G] {f : G →+ A} (hf : Measurable f) (hs : Function.Surjective f)
    (a : A) : μ {x | f x = a} = 0 := by
  by_contra h
  apply Set.not_countable_univ (α := A)
  apply (Measure.countable_meas_level_set_pos (μ := μ) hf).mono
  intro b _
  obtain ⟨y,hy⟩ := hs (a - b)
  have he : {x | f x = b} = (fun x => y+x) ⁻¹' {x | f x = a} := by
    ext x
    simp [hy,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  change 0 < μ {x | f x = b}
  rw [he,measure_preimage_add]
  exact pos_iff_ne_zero.mpr h

theorem avoid_countable {J : Type*} [Countable J]
    (μ : Measure G) [SFinite μ] [Measure.IsAddLeftInvariant μ] [MeasurableAdd G]
    (f : J → G →+ A) (a : J → A) (hm : ∀ j, Measurable (f j))
    (hs : ∀ j, Function.Surjective (f j)) :
    ∀ᵐ x ∂μ, ∀ j, f j x ≠ a j := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  simpa only [ne_eq,not_not] using phase_null μ (hm j) (hs j) (a j)

end QV.TypeA
