import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! Small torsion in arbitrary abelian groups, applied to the Weyl
stabilizers in rank two. The coordinates of a torus are additive here. -/
namespace QV.Generation

variable {A : Type*} [AddCommGroup A]
def high (u : A) : Prop := (2 : ℤ) • u ≠ 0 ∧ (3 : ℤ) • u ≠ 0

theorem low_uniform (h : ∀ x : A, ¬ high x) :
    (∀ x : A, (2 : ℤ) • x = 0) ∨ (∀ x : A, (3 : ℤ) • x = 0) := by
  by_contra! he
  obtain ⟨⟨x,hx⟩,y,hy⟩ := he
  have h3 : (3 : ℤ) • x = 0 := by_contra fun n => h x ⟨hx,n⟩
  have h2 : (2 : ℤ) • y = 0 := by_contra fun n => h y ⟨n,hy⟩
  apply h (x+y)
  simp only [high, smul_add, h2, h3, add_zero, zero_add, ne_eq]
  exact ⟨hx,hy⟩

theorem no_alternating_three {u : A} (hu : high u) (v : A)
    (h0 : (2 : ℤ) • v = 0) (h1 : (3 : ℤ) • (v+u) = 0)
    (h2 : (2 : ℤ) • (v+u+u) = 0) : False := by
  apply hu.1
  linear_combination (norm := module) (2 : ℤ) • h1 - (2 : ℤ) • h0 - h2

theorem low_after_three {u v : A} (hu : high u) (hv : (3 : ℤ) • v = 0)
    (hl : ¬ high (v+u)) : (2 : ℤ) • (v+u) = 0 := by
  by_contra hn
  apply hl
  exact ⟨hn, by rw [smul_add, hv, zero_add]; exact hu.2⟩

theorem low_after_two {u v : A} (hu : high u) (hv : (2 : ℤ) • v = 0)
    (hl : ¬ high (v+u)) : (3 : ℤ) • (v+u) = 0 := by
  by_contra hn
  apply hl
  exact ⟨by rw [smul_add, hv, zero_add]; exact hu.1, hn⟩

theorem four_translates {u : A} (hu : high u) (v : A) :
    high v ∨ high (v+u) ∨ high (v+u+u) ∨ high (v+u+u+u) := by
  by_contra! he
  obtain ⟨h0,h1,h2,h3⟩ := he
  by_cases h : (2 : ℤ) • v = 0
  · have b := low_after_two hu h h1
    exact no_alternating_three hu v h b (low_after_three hu b h2)
  · have a : (3 : ℤ) • v = 0 := by_contra fun n => h0 ⟨h,n⟩
    have b := low_after_three hu a h1
    have c := low_after_two hu b h2
    exact no_alternating_three hu (v+u) b c (low_after_three hu c h3)

theorem high_generate {u : A} (hu : high u) (H : AddSubgroup A)
    (h : ∀ x : A, high x → x ∈ H) : H = ⊤ := by
  have a := h u hu
  rw [eq_top_iff]
  intro x _
  have strip (v : A) (hv : v + u ∈ H) : v ∈ H := by
    simpa only [add_sub_cancel_right] using H.sub_mem hv a
  rcases four_translates hu x with b | b | b | b
  · exact h _ b
  · exact strip _ (h _ b)
  · exact strip _ (strip _ (h _ b))
  · exact strip _ (strip _ (strip _ (h _ b)))

theorem two_subgroups (H K : AddSubgroup A) (h : ∀ x, x ∈ H ∨ x ∈ K) :
    H = ⊤ ∨ K = ⊤ := by
  by_contra! he
  obtain ⟨a,ha⟩ := Set.exists_of_ssubset (show (H : Set A) ⊂ Set.univ from
    Set.ssubset_univ_iff.mpr (fun e => he.1 (SetLike.coe_injective e)))
  obtain ⟨b,hb⟩ := Set.exists_of_ssubset (show (K : Set A) ⊂ Set.univ from
    Set.ssubset_univ_iff.mpr (fun e => he.2 (SetLike.coe_injective e)))
  rcases h (a+b) with x | x
  · exact ha.2 (show a ∈ H by simpa using H.sub_mem x ((h b).resolve_right hb.2))
  · exact hb.2 (show b ∈ K by simpa using K.sub_mem x ((h a).resolve_left ha.2))

theorem two_high_reflections {ι : Type*} (H : ι → AddSubgroup A)
    {u : A} (hu : high u) (cover : ∀ x, high x → ∃ i, x ∈ H i)
    (proper : ∀ i, H i ≠ ⊤) :
    ∃ i j, i ≠ j ∧ u ∈ H i ∧ ∃ v, high v ∧ v ∈ H j := by
  obtain ⟨i,hi⟩ := cover u hu
  have outside : ∃ v, high v ∧ v ∉ H i := by
    by_contra! bad
    exact proper i (high_generate hu (H i) bad)
  obtain ⟨v,hv,hvi⟩ := outside
  obtain ⟨j,hj⟩ := cover v hv
  exact ⟨i,j,fun e => hvi (e.symm ▸ hj),hi,v,hv,hj⟩

end QV.Generation
