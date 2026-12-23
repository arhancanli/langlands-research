import MixedHolder
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Mixed

open Finset

theorem bernoulli_mean (p : ℝ) : p*(1-p)+(1-p)*(-p)=0 := by ring

theorem bernoulli_second (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ p*(1-p)^2+(1-p)*(-p)^2 ∧ p*(1-p)^2+(1-p)*(-p)^2 ≤ p := by
  rw [show p*(1-p)^2+(1-p)*(-p)^2=p*(1-p) by ring]
  exact ⟨mul_nonneg hp (sub_nonneg.mpr hq),by nlinarith⟩

theorem bernoulli_fourth (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    p*(1-p)^4+(1-p)*(-p)^4 ≤ p := by
  apply le_trans _ (bernoulli_second p hp hq).2
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hp
    nlinarith only [mul_nonneg (sq_nonneg (1-p))
      (show 0 ≤ 1-(1-p)^2 by nlinarith)]
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq)
    nlinarith only [mul_nonneg (sq_nonneg p)
      (show 0 ≤ 1-p^2 by nlinarith)]

theorem bounded_moment {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, |x i| ≤ b)
    (hs : ∑ i ∈ s, w i * (x i)^2 ≤ b) :
    ∑ i ∈ s, w i * (x i)^4 ≤ b^3 := by
  calc
    _ ≤ (∑ i ∈ s, w i * (x i)^2) * b^2 := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hh : x i^2 ≤ b^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i hi) 2
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      exact le_trans (le_of_eq (by ring : x i^4=x i^2*x i^2))
        (mul_le_mul_of_nonneg_left hh (sq_nonneg (x i)))
    _ ≤ b*b^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

theorem large_mass (s : ℝ) (hs : 1 ≤ s) : s+3*s^2 ≤ 4*s^3 := by
  have h1 := mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hs)
  have h2 := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs)
  nlinarith

theorem zero_limit (u c : ℝ)
    (h : ∀ t : ℝ, ∃ s, t < s ∧ (s*u)^4 ≤ c*s^3) : u=0 := by
  by_contra hne
  have hu := pow_pos (sq_pos_of_ne_zero hne) 2
  rw [← pow_mul] at hu
  obtain ⟨s,hs,hb⟩ := h (max 0 (c / u^4))
  have hs' : 0 < s := (le_max_left _ _).trans_lt hs
  have hlt := (div_lt_iff₀ hu).mp ((le_max_right _ _).trans_lt hs)
  have hc := mul_lt_mul_of_pos_left hlt (pow_pos hs' 3)
  apply (not_lt_of_ge hb)
  calc
    _ = s^3*c := mul_comm _ _
    _ < s^3 * (s*u^(2*2)) := hc
    _ = _ := by ring

end QV.Mixed
