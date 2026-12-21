import DensityRows

/-! Combine the real exponent choices with the finite bounds for a block. -/
noncomputable section
open Finset Real
namespace QV.Density

variable {ι : Type*} {s : Finset ι} {M S : ι → ℝ}
variable {a d t r n u L b : ℝ} {k : ℕ}

structure Witness (s : Finset ι) (M S : ι → ℝ) (d r n u L : ℝ) : Prop where
  scale : 0 ≤ u
  loss : 0 ≤ L
  hm : ∀ i ∈ s, 0 ≤ M i
  hs : ∀ i ∈ s, 0 ≤ S i
  large : ∀ i ∈ s, exp (d*(r+n)*u/2-L) ≤ M i*S i
  inverse : ∑ i ∈ s, (M i)^2 ≤ exp (invCost r*u+L)
  trivial : ∀ i ∈ s, S i ≤ exp (n*u/2+L)
  ordinary : ∑ i ∈ s, (S i)^4 ≤ exp (u+L)

theorem use_moment (hw : Witness s M S d r n u L)
    (hfit : Fits d t r n k b)
    (hk : ∑ i ∈ s, (S i)^(2*k) ≤ exp (b*u+L)) :
    (s.card : ℝ) ≤ 2 * exp (rate d t*u+5*L) := by
  apply count hw.hs hw.large hw.inverse hk
  unfold Fits at hfit
  nlinarith only [mul_le_mul_of_nonneg_right hfit hw.scale, hw.loss,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw.loss]

theorem use_trivial (hw : Witness s M S d r n u L)
    (hfit : Plain d t r n) : (s.card : ℝ) ≤ 2 * exp (rate d t*u+5*L) := by
  apply count_plain hw.hm hw.large hw.inverse hw.trivial
  unfold Plain at hfit
  nlinarith only [mul_le_mul_of_nonneg_right hfit hw.scale]

theorem use_four (hw : Witness s M S d r n u L)
    (hfit : Fits d t r n 2 1) : (s.card : ℝ) ≤ 2 * exp (rate d t*u+5*L) := by
  apply use_moment (k:=2) (b:=1) hw
  · simpa only [Nat.cast_ofNat] using hfit
  · rw [one_mul]
    exact hw.ordinary

theorem long_detector (hw : Witness s M S d r n u L)
    (hd : 0 ≤ d) (hb : d ≤ 5/6)
    (hrt : r ≤ longLen d) (hl : longLen d ≤ r+n) :
    (s.card : ℝ) ≤ 2 * exp (rate d (longLen d)*u+5*L) := by
  rcases long_range hd hb hrt hl with h|h
  · exact use_four hw h
  · exact use_trivial hw h

theorem short_detector (hw : Witness s M S d r n u L)
    (h6 : ∑ i ∈ s, (S i)^6 ≤ exp (sixCost a n*u+L))
    (h8 : n ≤ 1/8 → ∑ i ∈ s, (S i)^8 ≤ exp (u+L))
    (ha : 1 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 2/3)
    (hrt : r ≤ shortLen a d) (hl : shortLen a d ≤ r+n) :
    (s.card : ℝ) ≤ 2 * exp (rate d (shortLen a d)*u+5*L) := by
  rcases short_range ha hd hb hrt hl with h|h|h|⟨hn,h⟩
  · exact use_four hw h
  · exact use_trivial hw h
  · exact use_moment (k:=3) hw (by simpa only [Nat.cast_ofNat] using h) h6
  · apply use_moment (k:=4) (b:=1) hw
    · simpa only [Nat.cast_ofNat] using h
    · rw [one_mul]
      exact h8 hn

end QV.Density
