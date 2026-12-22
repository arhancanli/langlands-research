import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Mirror

/-! On a local ambient surface, the gluing uses the full scheme
intersection. At a multiple contact one cannot just match values
on the reduced intersection. -/

variable {R : Type*} [CommRing R]

theorem patch_pair (f g a b : R) :
    (∃ u v : R, a - b = f*u + g*v) ↔
    ∃ t : R, f ∣ t-a ∧ g ∣ t-b := by
  constructor
  · rintro ⟨u,v,e⟩
    refine ⟨a - f*u,⟨-u,by ring⟩,v,?_⟩
    rw [sub_right_comm, e, add_sub_cancel_left]
  · rintro ⟨t,⟨u,p⟩,⟨v,q⟩⟩
    exact ⟨-u,v,by rw [mul_neg,← p,← q]; ring⟩

theorem patch_ambiguity (f g : R) (regular : ∀ x, g ∣ f*x → g ∣ x) (s t : R)
    (a : f ∣ s-t) (b : g ∣ s-t) : f*g ∣ s-t := by
  obtain ⟨x,hx⟩ := a
  rw [hx] at b ⊢
  obtain ⟨k,rfl⟩ := regular x b
  exact ⟨k,(mul_assoc _ _ _).symm⟩

theorem cut_zero_section (d : ℕ) (s t : R) (hd : d ≠ 0) :
    ((0:R)^d - s) * t = -(s*t) := by
  rw [zero_pow hd,zero_sub,neg_mul]

theorem cut_fiber (w : R) (d : ℕ) :
    w*(w^d - 0) = w^(d+1) := by rw [sub_zero,pow_succ']

theorem contact_length {M : ℕ} (u z : R) (hu : IsUnit u) (w : R) :
    (z^M*u)*z ∣ w ↔ z^(M+1) ∣ w := by
  rw [pow_succ,mul_right_comm]
  constructor
  · exact fun h => dvd_trans (dvd_mul_right _ _) h
  · obtain ⟨v,rfl⟩ := hu
    rintro ⟨x,h⟩
    refine ⟨↑v⁻¹*x,?_⟩
    rw [h,← mul_assoc, mul_assoc (z^M*z), Units.mul_inv, mul_one]

end QV.Mirror
