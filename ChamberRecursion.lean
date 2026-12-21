import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-! The order condition plus the cusp rule determine a unique assignment.
A length zero is an absent string. Labels need not form a finite type if
each has only finitely many lower neighbors. -/
namespace QV.Chamber
open Finset

structure Labels (ι : Type*) where
  d : ι → ℕ
  low : ι → Finset ι
  smaller : ∀ i, ∀ j ∈ low i, d j < d i
  opposite : ∀ i, ∀ j ∈ low i, d i % 2 ≠ d j % 2

namespace Labels
variable {ι : Type*} (D : Labels ι)

def joined (i j : ι) : Prop := j ∈ D.low i ∨ i ∈ D.low j

def strict (a : ι → ℕ) : Prop := ∀ i, ∀ j ∈ D.low i, a j < a i

def passes (a : ι → ℕ) : Prop :=
  ∀ i, 2 ≤ a i → ∃ j, D.joined i j ∧ a j + 1 = a i

def valid (a : ι → ℕ) : Prop :=
  (∀ i, a i ≤ D.d i ∧ a i % 2 = D.d i % 2) ∧ D.passes a ∧ D.strict a

def height (i : ι) : ℕ :=
  max (D.d i % 2) ((D.low i).attach.sup (fun j => height j.val + 1))
termination_by D.d i
decreasing_by exact D.smaller _ _ j.property

theorem height_eq (i : ι) :
    D.height i = max (D.d i % 2) ((D.low i).sup (fun j => D.height j + 1)) := by
  rw [height]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    exact Finset.le_sup (f := fun k => D.height k + 1) j.property
  · apply Finset.sup_le
    intro j hj
    exact Finset.le_sup (f := fun k : ↥(D.low i) => D.height k.val + 1)
      (mem_attach (D.low i) ⟨j,hj⟩)

theorem height_strict : D.strict D.height := by
  intro i j hj
  rw [height_eq D i]
  exact le_trans (le_sup (f := fun t => D.height t + 1) hj) (le_max_right _ _)

theorem height_small_or_step (i : ι) :
    D.height i = D.d i % 2 ∨
      ∃ j ∈ D.low i, D.height j + 1 = D.height i := by
  by_cases h : (D.low i).Nonempty
  · obtain ⟨j,hj,he⟩ := exists_mem_eq_sup _ h (fun k => D.height k + 1)
    right
    refine ⟨j,hj,?_⟩
    rw [height_eq D i,he]
    omega
  · left
    rw [height_eq D i,not_nonempty_iff_eq_empty.mp h,sup_empty]
    exact max_eq_left (Nat.zero_le _)

theorem height_bounds (i : ι) : D.height i ≤ D.d i ∧ D.height i % 2 = D.d i % 2 := by
  induction i using (measure D.d).wf.induction with
  | h i ih =>
    rcases height_small_or_step D i with e | ⟨j,hj,e⟩
    · omega
    · have hs := D.smaller i j hj
      have hp := D.opposite i j hj
      have hb := ih j hs
      omega

theorem height_passes : D.passes D.height := by
  intro i hi
  rcases height_small_or_step D i with e | ⟨j,hj,e⟩
  · omega
  · exact ⟨j,Or.inl hj,e⟩

theorem height_valid : D.valid D.height :=
  ⟨D.height_bounds,D.height_passes,D.height_strict⟩

theorem witness_below (a : ι → ℕ) (ha : D.valid a) (i : ι) (hi : 2 ≤ a i) :
    ∃ j ∈ D.low i, a j + 1 = a i := by
  obtain ⟨j,hj,e⟩ := ha.2.1 i hi
  rcases hj with h | h
  · exact ⟨j,h,e⟩
  · have := ha.2.2 j i h
    omega

theorem valid_eq_height (a : ι → ℕ) (ha : D.valid a) : a = D.height := by
  funext i
  induction i using (measure D.d).wf.induction with
  | h i ih =>
    have p := (ha.1 i).2
    apply le_antisymm
    · by_cases hb : 2 ≤ a i
      · obtain ⟨j,hj,e⟩ := D.witness_below a ha i hb
        have := D.height_strict i j hj
        rw [ih j (D.smaller i j hj)] at e
        omega
      · have := (D.height_bounds i).2
        omega
    · rcases height_small_or_step D i with e | ⟨j,hj,e⟩
      · omega
      · have := ha.2.2 i j hj
        rw [ih j (D.smaller i j hj)] at this
        omega

theorem unique_assignment : ∃! a, D.valid a :=
  ⟨D.height,D.height_valid,D.valid_eq_height⟩

end Labels
end QV.Chamber
