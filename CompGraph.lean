import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

noncomputable section
namespace QV.Companions

open Finset

structure Segments (I : Type) where
  l : I → ℤ
  r : I → ℤ
  valid : ∀ i, l i ≤ r i

namespace Segments

variable {I J : Type} [Fintype I] [Fintype J]

def unlinked (s : Segments I) : Prop :=
  ∀ i j, s.l i < s.l j → s.r i < s.r j → s.r i + 1 < s.l j

def through (s : Segments I) (a b : ℤ) :=
  univ.filter fun i => s.l i ≤ a ∧ b ≤ s.r i

def count (s : Segments I) (x : ℤ) := (s.through x x).card

end Segments

open Segments

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- Restriction preserves each interval on every chosen constituent
of the restriction of its common Weil representation. -/
theorem unlinked_of_restriction (s : Segments I) (t : Segments J)
    (f : I → J) (hl : ∀ i, t.l (f i) = s.l i) (hr : ∀ i, t.r (f i) = s.r i)
    (ht : t.unlinked) : s.unlinked := by
  intro i j h k
  have hv := ht (f i) (f j)
  simpa only [hl, hr] using hv (by simpa only [hl] using h) (by simpa only [hr] using k)

theorem through_iff (s : Segments I) (i : I) (a b : ℤ) :
    i ∈ s.through a b ↔ s.l i ≤ a ∧ b ≤ s.r i := by
  simp [through]

theorem through_le (s : Segments I) {a b x : ℤ} (h : a ≤ x) (k : x ≤ b) :
    (s.through a b).card ≤ s.count x := by
  apply card_le_card
  intro i hi
  rw [through_iff] at hi ⊢
  exact ⟨hi.1.trans h, k.trans hi.2⟩

/-- In an unlinked multisegment every interval through a minimum
of the multiplicity function on [a,b] covers the entire segment. -/
theorem minimum_covers (s : Segments I) (hu : s.unlinked)
    {a b x : ℤ} (h : a ≤ x) (k : x ≤ b)
    (hm : ∀ z, a ≤ z → z ≤ b → s.count x ≤ s.count z) :
    s.through x x = s.through a b := by
  refine Subset.antisymm ?_ ?_
  · intro i hi
    have hi' := (through_iff _ _ _ _).mp hi
    rw [through_iff]
    constructor
    · by_contra bad
      let z := s.l i - 1
      have sub : s.through z z ⊂ s.through x x := by
        refine ⟨?_, fun back => ?_⟩
        · intro j hj
          rw [through_iff] at hj ⊢
          dsimp [z] at hj
          refine ⟨by omega, ?_⟩
          by_contra miss
          have := hu j i (by omega) (by omega)
          omega
        · have hh := (through_iff _ _ _ _).mp (back hi)
          dsimp [z] at hh
          omega
      exact (not_lt.mpr (hm z (by dsimp [z]; omega) (by dsimp [z]; omega)))
        (card_lt_card sub)
    · by_contra bad
      let z := s.r i + 1
      have sub : s.through z z ⊂ s.through x x := by
        refine ⟨?_, fun back => ?_⟩
        · intro j hj
          rw [through_iff] at hj ⊢
          dsimp [z] at hj
          refine ⟨?_,by omega⟩
          by_contra miss
          have := hu i j (by omega) (by omega)
          omega
        · have hh := (through_iff _ _ _ _).mp (back hi)
          dsimp [z] at hh
          omega
      exact (not_lt.mpr (hm z (by dsimp [z]; omega) (by dsimp [z]; omega)))
        (card_lt_card sub)
  · intro i hi
    rw [through_iff] at hi ⊢
    exact ⟨hi.1.trans h,k.trans hi.2⟩

theorem through_dominates (s : Segments I) (t : Segments J)
    (hu : s.unlinked) (hc : ∀ z, s.count z = t.count z) (a b : ℤ) (h : a ≤ b) :
    (t.through a b).card ≤ (s.through a b).card := by
  obtain ⟨x,hx,minimal⟩ := exists_min_image (Icc a b) s.count
    ⟨a,mem_Icc.mpr ⟨le_rfl,h⟩⟩
  obtain ⟨ha,hb⟩ := mem_Icc.mp hx
  have he := minimum_covers s hu ha hb (fun z hz ht => minimal z (mem_Icc.mpr ⟨hz,ht⟩))
  rw [← he]
  change _ ≤ s.count x
  rw [hc]
  exact through_le t ha hb

theorem generic_ranks (s : Segments I) (t : Segments J)
    (hs : s.unlinked) (ht : t.unlinked) (hc : ∀ z, s.count z = t.count z)
    (a b : ℤ) (h : a ≤ b) :
    (s.through a b).card = (t.through a b).card :=
  le_antisymm (through_dominates t s ht (fun z => (hc z).symm) a b h)
    (through_dominates s t hs hc a b h)

end QV.Companions
