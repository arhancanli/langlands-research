import CoprimeCut
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace QV.Coprime

open Finset
variable {A : Type*} [PartialOrder A]

def lower (s : Finset A) : Prop := ∀ a ∈ s, ∀ b ≤ a, b ∈ s

/-- Among minimum-cost subsets of given size, break ties by a
strictly increasing second weight. No distinct-value hypothesis. -/
theorem lower_minimum [Fintype A] (w : A → ℚ) (ord : Monotone w)
    (r : A → ℕ) (strict : StrictMono r) (d : ℕ) (hd : d ≤ Fintype.card A) :
    ∃ s : Finset A, s.card = d ∧ lower s ∧
      ∀ t : Finset A, t.card = d → ∑ a ∈ s, w a ≤ ∑ a ∈ t, w a := by
  classical
  let S := powersetCard d (univ : Finset A)
  have full (t : Finset A) : t ∈ S ↔ t.card = d := by simp [S]
  have ne : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hd)
  obtain ⟨s₀,hs₀,min₀⟩ := exists_min_image S (fun t => ∑ a ∈ t, w a) ne
  let U := S.filter (fun t => (∑ a ∈ t, w a) = ∑ a ∈ s₀, w a)
  have good : U.Nonempty := ⟨s₀,mem_filter.mpr ⟨hs₀,rfl⟩⟩
  obtain ⟨s,hs,min⟩ := exists_min_image U (fun t => ∑ a ∈ t, r a) good
  obtain ⟨sm,se⟩ := mem_filter.mp hs
  refine ⟨s, (full s).mp sm, ?_, ?_⟩
  · intro a ha b le
    by_contra bad
    have lt : b < a := lt_of_le_of_ne le (by rintro rfl; exact bad ha)
    have absent : b ∉ s.erase a := by simp [bad]
    let t := insert b (s.erase a)
    have ht : t ∈ S := by
      apply (full t).mpr
      rw [← (full s).mp sm]
      simp only [t,card_insert_of_notMem absent,card_erase_add_one ha]
    have equal : (∑ j ∈ t, w j) = ∑ j ∈ s₀, w j := by
      apply le_antisymm _ (min₀ t ht)
      rw [← se, show t = insert b (s.erase a) from rfl,
          sum_insert absent, sum_erase_eq_sub ha]
      linarith [ord le]
    have h := min t (mem_filter.mpr ⟨ht,equal⟩)
    change (∑ j ∈ s, r j) ≤ ∑ j ∈ insert b (s.erase a), r j at h
    rw [sum_insert absent] at h
    have hm := sum_erase_add s r ha
    have he := strict lt
    omega
  · intro t ht
    rw [se]
    exact min₀ t ((full t).mpr ht)

theorem grid_minimum {n m : ℕ} (x : Fin n → ℚ) (y : Fin m → ℚ)
    (hx : Monotone x) (hy : Monotone y) (d : ℕ) (hd : d ≤ n*m) :
    ∃ s : Finset (Fin n × Fin m), s.card = d ∧ lower s ∧
      ∀ t : Finset (Fin n × Fin m), t.card = d → cost x y s ≤ cost x y t := by
  refine lower_minimum (A := Fin n × Fin m) (fun e => x e.1 + y e.2) ?_
    (fun e => e.1.val + e.2.val) ?_ d (by simpa using hd)
  · intro a b h
    exact add_le_add (hx h.1) (hy h.2)
  · rintro ⟨a,b⟩ ⟨c,d'⟩ h
    have h1 : a ≤ c := h.le.1
    have h2 : b ≤ d' := h.le.2
    have h3 : a ≠ c ∨ b ≠ d' := by
      by_contra! e
      exact h.ne (Prod.ext e.1 e.2)
    change a.val + b.val < c.val + d'.val
    omega

end QV.Coprime
