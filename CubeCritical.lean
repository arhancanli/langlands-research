import CubeKernel

/-! Two cosets suffice in a local ring where 2 and 3 are units. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] {I : Ideal R}
variable {k : Type*} [Field k] {f : R →+* k}

theorem div_mem {a b : R} (ha : IsUnit a) (hb : a*b ∈ I) : b∈I := by
  have h := I.mul_mem_left (↑ha.unit⁻¹ : R) hb
  have he : (↑ha.unit⁻¹ : R)*a=1 := ha.unit.inv_mul
  rwa [← mul_assoc,he,one_mul] at h

theorem two_classes (hf : ∀ a, f a ≠ 0 → IsUnit a) (h2 : IsUnit (2:R))
    (x y : Rˣ) (L : R) (he : L*(y.val^2-x.val^2) ∈ I) :
    L*(y.val-x.val) ∈ I ∨ L*(y.val+x.val) ∈ I := by
  by_cases h : f (y.val+x.val) ≠ 0
  · left
    apply div_mem (hf _ h)
    rwa [show (y.val+x.val)*(L*(y.val-x.val)) = L*(y.val^2-x.val^2) by ring]
  right
  have hh : f (y.val-x.val) ≠ 0 := by
    intro hz
    have hn := (h2.mul y.isUnit).map f
    rw [show 2*y.val=(y.val+x.val)+(y.val-x.val) by ring,map_add,hz,add_zero] at hn
    exact h hn.ne_zero
  apply div_mem (hf _ hh)
  rwa [show (y.val-x.val)*(L*(y.val+x.val)) = L*(y.val^2-x.val^2) by ring]

variable [Fintype R] [Fintype I]

theorem critical_card (hf : ∀ a, f a ≠ 0 → IsUnit a) (h2 : IsUnit (2:R))
    (A T L : R) (hs : ∀ x ∈ critical I A T, ∀ y ∈ critical I A T,
       L*(y.val^2-x.val^2) ∈ I) :
    (critical I A T).card ≤ 2*(Fintype.card I*(kill L).card) := by
  by_cases he : (critical I A T).Nonempty
  · obtain ⟨x,hx⟩ := he
    let s := nearKill I L
    let u := s.image (fun z => z+x.val)
    let v := s.image (fun z => z-x.val)
    have hc : (critical I A T).card ≤ (u ∪ v).card := by
      refine card_le_card_of_injOn Units.val ?_ Units.val_injective.injOn
      intro y hy
      apply mem_union.mpr
      rcases two_classes hf h2 x y L (hs x hx y hy) with h|h
      · exact Or.inl (mem_image.mpr ⟨y.val-x.val,mem_filter.mpr ⟨mem_univ _,h⟩,
            sub_add_cancel _ _⟩)
      · exact Or.inr (mem_image.mpr ⟨y.val+x.val,mem_filter.mpr ⟨mem_univ _,h⟩,
            add_sub_cancel_right _ _⟩)
    rw [two_mul]
    exact hc.trans ((card_union_le u v).trans
       (Nat.add_le_add (card_image_le.trans (near_card I L))
         (card_image_le.trans (near_card I L))))
  simp [not_nonempty_iff_eq_empty.mp he]

omit [Fintype I] in
theorem diff_cubic (A T : R) (h3 : IsUnit (3:R)) :
    ∀ x ∈ critical I A T, ∀ y ∈ critical I A T,
           T*(y.val^2-x.val^2) ∈ I := by
  intro x hx y hy
  apply div_mem h3
  rw [show 3*(T*(y.val^2-x.val^2)) = deriv1 A T y.val - deriv1 A T x.val
    by unfold deriv1; ring]
  exact I.sub_mem (mem_filter.mp hy).2 (mem_filter.mp hx).2

omit [Fintype I] in
theorem diff_dilate (B ρ : Rˣ) (he : ρ^3=B) (T : R) (h3 : IsUnit (3:R)) :
    ∀ x ∈ critical I (3*(1-ρ.val)) T, ∀ y ∈ critical I (3*(1-ρ.val)) T,
           (1-B.val)*(y.val^2-x.val^2) ∈ I := by
  intro x hx y hy
  have hd : (1-ρ.val)*(y.val^2-x.val^2) ∈ I := by
    apply div_mem h3
    rw [show 3*((1-ρ.val)*(y.val^2-x.val^2)) =
      y.val^2*deriv1 (3*(1-ρ.val)) T x.val - x.val^2*deriv1 (3*(1-ρ.val)) T y.val
      by unfold deriv1; ring]
    exact I.sub_mem (I.mul_mem_left _ (mem_filter.mp hx).2)
                    (I.mul_mem_left _ (mem_filter.mp hy).2)
  rw [← he,Units.val_pow_eq_pow_val,show 1-ρ.val^3=(1+ρ.val+ρ.val^2)*(1-ρ.val)
      by ring,mul_assoc]
  exact I.mul_mem_left _ hd

end QV.Cube
