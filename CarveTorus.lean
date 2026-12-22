import CarvePair
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace QV.Carve

/-! Recover the partition from the subsets with abelian product.
The cocharacters used here vanish on the additional one-dimensional
coordinates. The input P can mean membership in their rational span. -/

open Finset
variable {I J D : Type*} [DecidableEq I] [DecidableEq J] [Fintype I]
    (f : I → J) (W : I → D → ℤ)

omit [DecidableEq J] in
theorem constant_on_block (h : PairTest f W)
    (a : I → ℤ) (zero : ∀ z, ∑ i, a i * W i z = 0)
    (i j : I) (same : f i = f j) : a i = a j := by
  by_cases he : i = j
  · rw [he]
  obtain ⟨z,hz⟩ := h i j same he
  have t := zero z
  simp_rw [hz, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero] at t
  simpa [sub_eq_zero] using t

theorem union_property (h : PairTest f W)
    (s : Finset I) (zero : ∀ z, ∑ i ∈ s, W i z = 0)
    (i : I) (hi : i ∈ s) : block f i ⊆ s := by
  intro j hj
  rw [block_char] at hj
  by_cases he : i = j
  · rwa [← he]
  obtain ⟨z,hz⟩ := h i j hj.symm he
  by_contra hn
  have t := zero z
  simp [hz, sum_sub_distrib, hi, hn] at t

theorem minimal_subset (h : PairTest f W) (s : Finset I)
    (zero : ∀ z, ∑ i ∈ s, W i z = 0) (i : I) (hi : i ∈ s)
    (small : s ⊆ block f i) : s = block f i :=
  Subset.antisymm small (union_property f W h s zero i hi)

omit [DecidableEq I] in
theorem cover_identifies (x y : I) (h : f x = f y) : block f x = block f y := by
  ext z
  rw [block_char, block_char, h]

omit [DecidableEq I] in
theorem disjoint_blocks (x y : I) (h : f x ≠ f y) :
    Disjoint (block f x) (block f y) := by
  apply disjoint_left.mpr
  intro z hz hw
  rw [block_char] at hz hw
  exact h (hz.symm.trans hw)

theorem normalizer (P : Finset I → Prop)
    (cut : ∀ s, P s → ∀ x ∈ s, block f x ⊆ s)
    (isBlock : ∀ x, P (block f x)) (e : Equiv.Perm I)
    (pos : ∀ s, P s → P (s.image e))
    (neg : ∀ s, P s → P (s.image e.symm)) (x : I) :
    (block f x).image e = block f (e x) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hx : x ∈ (block f (e x)).image e.symm :=
      mem_image.mpr ⟨e x, block_self _ _, e.symm_apply_apply x⟩
    have ht := cut _ (neg _ (isBlock (e x))) _ hx hz
    obtain ⟨t,ht,he⟩ := mem_image.mp ht
    rwa [← he, e.apply_symm_apply]
  · exact cut _ (pos _ (isBlock x)) _ (mem_image_of_mem e (block_self _ _))

theorem fixed_by_tag {T : Type*} (tag : I → T)
    (dist : ∀ x y, (block f x).card = (block f y).card → tag x = tag y → f x = f y)
    (e : Equiv.Perm I) (perm : ∀ x, (block f x).image e = block f (e x))
    (pres : ∀ x, tag (e x) = tag x) : ∀ x, f (e x) = f x := by
  intro x
  apply dist _ _ _ (pres x)
  rw [← perm, card_image_of_injective _ e.injective]

end QV.Carve
