import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! Norm spacing in a fractional ideal of a genuine number field. -/
noncomputable section
open NumberField FractionalIdeal Finset
open scoped nonZeroDivisors
namespace QV.RaySpacing
variable {K : Type*} [Field K] [NumberField K]

theorem fractional_lower (t B : Ideal (𝓞 K)) (x : K) (hx : x ≠ 0) (hb : B ≠ ⊥)
    (hin : spanSingleton (𝓞 K)⁰ x * (B : FractionalIdeal (𝓞 K)⁰ K) ≤ t) :
    (Ideal.absNorm t : ℝ) ≤ (↑|Algebra.norm ℚ x|:ℝ) * Ideal.absNorm B := by
  obtain ⟨A,hA⟩ := le_one_iff_exists_coeIdeal.mp (hin.trans coeIdeal_le_one)
  have hAB : A ≤ t := (coeIdeal_le_coeIdeal K).mp (hA.le.trans hin)
  have hn : A ≠ ⊥ := coeIdeal_ne_zero (K:=K) |>.mp (by
    rw [hA]
    exact mul_ne_zero (spanSingleton_ne_zero_iff.mpr hx) (coeIdeal_ne_zero.mpr hb))
  have hd := Ideal.absNorm_dvd_absNorm_of_le hAB
  have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)) hd
  have h₂ := congrArg FractionalIdeal.absNorm hA
  rw [map_mul, coeIdeal_absNorm, coeIdeal_absNorm,absNorm_span_singleton] at h₂
  have h₃ := congrArg (fun x : ℚ => (x:ℝ)) h₂
  simp only [Rat.cast_natCast,Rat.cast_mul] at h₃
  exact (Nat.cast_le.mpr h₁).trans h₃.le

theorem arch_upper (x : K) (R : ℝ) (h : ∀ w : InfinitePlace K, w x ≤ R) :
    (↑|Algebra.norm ℚ x|:ℝ) ≤ R ^ Module.finrank ℚ K := by
  rw [← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro w _
    rw [← InfinitePlace.norm_embedding_eq]
    positivity
  · intro w _
    refine pow_le_pow_left₀ ?_ (h w) _
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_nonneg _

theorem separated (t B : Ideal (𝓞 K)) {x y : K} {R : ℝ}
    (hxy : x ≠ y) (hb : B ≠ ⊥)
    (hin : spanSingleton (𝓞 K)⁰ (x-y) * (B : FractionalIdeal (𝓞 K)⁰ K) ≤ t)
    (h : ∀ w : InfinitePlace K, w x ≤ R) (g : ∀ w : InfinitePlace K, w y ≤ R) :
    (Ideal.absNorm t : ℝ) ≤ (2*R)^Module.finrank ℚ K * Ideal.absNorm B := by
  apply (fractional_lower t B _ (sub_ne_zero.mpr hxy) hb hin).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply arch_upper
  intro w
  rw [← InfinitePlace.norm_embedding_eq, map_sub,two_mul]
  apply (norm_sub_le _ _).trans
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
  exact add_le_add (h w) (g w)

end QV.RaySpacing
