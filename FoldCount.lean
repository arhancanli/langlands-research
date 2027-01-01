import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs

noncomputable section
namespace QV.Equalize

open Finset

/-- If the trace of a class changes by a nonzero quantity under
multiplication by a kernel element, at least one lift detects it. -/
theorem detect_lift {A k : Type*} [AddCommGroup A] [AddCommGroup k]
    (L : A →+ k) (X Y : A) (h : L Y ≠ 0) :
    L X ≠ 0 ∨ L (Y + X) ≠ 0 := by
  by_cases hx : L X = 0
  · exact Or.inr (by simpa [map_add, hx] using h)
  · exact Or.inl hx

/-- The generic constituents account for the entire type dimension.
Every constituent is taken with its own copy in the indexing set. -/
theorem exhaust_type {ι : Type*} (T : Finset ι) (gen : ι → Prop)
    [DecidablePred gen] (d : ι → ℕ) (m c : ℕ)
    (positive : ∀ i ∈ T, 0 < d i)
    (same : ∀ i ∈ T, gen i → d i = m)
    (count : (T.filter gen).card = c)
    (size : ∑ i ∈ T, d i = c * m) :
    ∀ i ∈ T, gen i := by
  have eq : ∑ i ∈ T.filter gen, d i = c*m := by
    rw [sum_congr rfl (fun i hi =>
      same i (mem_filter.mp hi).1 (mem_filter.mp hi).2), sum_const, count]
    simp
  intro i hi
  by_contra ng
  have mp : i ∈ T.filter (fun j => ¬ gen j) := mem_filter.mpr ⟨hi, ng⟩
  have lt := (positive i hi).trans_le
    (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) mp)
  have part := sum_filter_add_sum_filter_not T gen d
  rw [eq,size] at part
  omega

/-- A nonempty finite-length object with only generic factors has
a generic simple subobject, whichever composition series is used. -/
theorem first_generic {ι : Type*} (T : Finset ι) (gen : ι → Prop)
    [DecidablePred gen] (d : ι → ℕ) (m c : ℕ)
    (positive : ∀ i ∈ T, 0 < d i)
    (same : ∀ i ∈ T, gen i → d i = m)
    (count : (T.filter gen).card = c)
    (size : ∑ i ∈ T, d i = c * m)
    (nonempty : 0 < c) :
    T.Nonempty ∧ ∀ i ∈ T, gen i := by
  rw [← count] at nonempty
  exact ⟨(card_pos.mp nonempty).mono (filter_subset _ _),
    exhaust_type T gen d m c positive same count size⟩

end QV.Equalize
