import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Triangular generation and separation by orbit dimension. -/
namespace QV.Discrete
open Finset

variable {I V : Type*} [Fintype I] [AddCommGroup V]
  {K : I → Type*} [∀ i, AddCommGroup (K i)]

/-- A support closed downwards by dimension. This surrogate permits subtracting a
transfer even if the subtraction introduces new terms of lower dimension. -/
def lower (dim : I → ℕ) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j, dim j < dim i → j ∈ s

omit [Fintype I] in
theorem lower_erase (dim : I → ℕ) (s : Finset I) [DecidableEq I] (h : lower dim s)
    (i : I) (hi : ∀ j ∈ s, dim j ≤ dim i) : lower dim (s.erase i) := by
  intro j hj k hkj
  obtain ⟨_,hs⟩ := mem_erase.mp hj
  refine mem_erase.mpr ⟨?_,h j hs k hkj⟩
  rintro rfl
  exact (not_lt_of_ge (hi j hs)) hkj

theorem orbit_span (dim : I → ℕ) (res : (i : I) → V →+ K i)
    (test : ∀ v, (∀ i, res i v = 0) → v = 0) (ker bad : AddSubgroup V)
    (sub : bad ≤ ker)
    (hit : ∀ i v, v ∈ ker → (∀ j, dim i < dim j → res j v = 0) →
        ∃ w ∈ bad, res i w = res i v ∧ ∀ j, j ≠ i → dim i ≤ dim j → res j w = 0) :
    bad = ker := by
  classical
  have step (s : Finset I) (low : lower dim s) (v : V) (hv : v ∈ ker)
      (hs : ∀ i, i ∉ s → res i v = 0) : v ∈ bad := by
    induction s using Finset.strongInductionOn generalizing v with
    | _ s ih =>
      by_cases h : s.Nonempty
      · obtain ⟨i,hi,top⟩ := s.exists_max_image dim h
        obtain ⟨w,hw,eq,van⟩ := hit i v hv fun j hj =>
          hs j fun hm => (not_lt_of_ge (top j hm)) hj
        have hz : v - w ∈ bad := by
          apply ih _ (erase_ssubset hi) (lower_erase dim s low i top) (v-w)
            (ker.sub_mem hv (sub hw))
          intro j hj
          rw [map_sub]
          by_cases he : j = i
          · subst j
            exact sub_eq_zero.mpr eq.symm
          · have hjs : j ∉ s := fun m => hj (mem_erase.mpr ⟨he,m⟩)
            have ge : dim i ≤ dim j := le_of_not_gt fun e => hjs (low i hi j e)
            rw [hs j hjs,van j he ge,sub_self]
        simpa only [sub_add_cancel] using bad.add_mem hz hw
      · have hz : v = 0 := test v fun i => hs i fun hi => h ⟨i,hi⟩
        rw [hz]
        exact bad.zero_mem
  exact le_antisymm sub fun v hv =>
    step univ (fun _ _ j _ => mem_univ j) v hv (fun j hn => (hn (mem_univ j)).elim)

/-- A nonzero relation is detected on a maximal torus among its
nonzero rational summands. The component tests may have different codomains. -/
theorem separate (dim : I → ℕ) (res : (i : I) → V →+ K i)
    (term : I → V) (rat : (i : I) → K i)
    (zero : ∀ i, rat i = 0 → term i = 0)
    (diag : ∀ i, res i (term i) = rat i)
    (off : ∀ i j, j ≠ i → dim j ≤ dim i → res i (term j) = 0) :
    ∑ i, term i = 0 ↔ ∀ i, rat i = 0 := by
  classical
  constructor
  · intro h i
    by_contra hn
    let s : Finset I := univ.filter fun j => rat j ≠ 0
    have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hn⟩⟩
    obtain ⟨a,ha,ht⟩ := s.exists_max_image dim hs
    have hv : res a (∑ i, term i) = 0 := by rw [h,map_zero]
    rw [map_sum, sum_eq_single a, diag] at hv
    · exact (mem_filter.mp ha).2 hv
    · intro j _ hj
      by_cases hz : rat j = 0
      · rw [zero j hz,map_zero]
      · exact off a j hj (ht j (mem_filter.mpr ⟨mem_univ _,hz⟩))
    · intro no
      exact (no (mem_univ _)).elim
  · exact fun h => sum_eq_zero fun i _ => zero i (h i)

end QV.Discrete
