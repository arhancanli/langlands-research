import RayShape
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Finite nonvanishing inequality with explicit first and second moment losses. -/
noncomputable section
open Finset QV.RayShape
namespace QV.RayProportion
variable {ι : Type*} (s : Finset ι) (L M : ι → ℂ)

def support : Finset ι := by
  classical
  exact s.filter fun i => L i ≠ 0

theorem restricted :
    (∑ i ∈ s, M i*L i) = ∑ i ∈ support s L, M i*L i := by
  classical
  symm
  exact sum_subset (filter_subset _ _) (by
    intro i hi hf
    have hl : L i = 0 := by
      by_contra h
      exact hf (mem_filter.mpr ⟨hi,h⟩)
    rw [hl,mul_zero])

theorem gram : ‖∑ i ∈ s, M i*L i‖^2 ≤
    (support s L).card * ∑ i ∈ s, ‖M i*L i‖^2 := by
  classical
  rw [restricted]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  apply le_trans (b := (↑(support s L).card : ℝ) * ∑ i ∈ support s L, ‖M i*L i‖^2)
  · simpa using sum_mul_sq_le_sq_mul_sq (support s L) (fun _ => (1:ℝ)) (fun i => ‖M i*L i‖)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

theorem finite_rate {A B : ℝ} (hs : 0 < s.card) (ha : 0 ≤ A) (hb : 0 < B)
    (h₁ : s.card*A ≤ ‖∑ i ∈ s, M i*L i‖)
    (h₂ : ∑ i ∈ s, ‖M i*L i‖^2 ≤ s.card*B) :
    A^2/B ≤ (support s L).card/(s.card:ℝ) := by
  have hu : 0 < (s.card:ℝ) := by positivity
  have h := (pow_le_pow_left₀ (mul_nonneg hu.le ha) h₁ 2).trans ((gram s L M).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
  rw [div_le_div_iff₀ hb hu]
  apply le_of_mul_le_mul_left _ hu
  linarith only [h]

def price (n : ℕ) (θ δ : ℝ) : ℝ :=
  1+(1+δ)/θ*((2*(n:ℝ)+2)/(2*n+1))

theorem moment_rate {n : ℕ} {θ δ ε : ℝ} (hs : 0 < s.card) (hn : 0 < n)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h₁ : s.card*(1-ε) ≤ ‖∑ i ∈ s, M i*L i‖)
    (h₂ : ∑ i ∈ s, ‖M i*L i‖^2 ≤ s.card*
      (1+(1+δ)/θ*(∫ t in (0:ℝ)..1, (slope n t)^2)+ε)) :
    (1-ε)^2/(price n θ δ + ε) ≤ (support s L).card/(s.card:ℝ) := by
  rw [square_integral hn] at h₂
  exact finite_rate s L M hs (sub_nonneg.mpr he') (by unfold price; positivity) h₁ h₂

theorem price_gap {n : ℕ} {θ δ : ℝ} (hθ : 0 < θ) (hδ : δ < 1) :
    price n θ δ - (3+δ)/(1-δ) =
      (1+δ)/θ * (1/(2*(n:ℝ)+1)+(1-δ-2*θ)/(1-δ)) := by
  unfold price
  have h : 0 < 1-δ := by linarith
  field_simp
  ring

theorem limit_rate {δ : ℝ} (hδ : δ < 1) (hd : 0 ≤ δ) :
    1/(1+(1+δ)/((1-δ)/2)) = (1-δ)/(3+δ) := by
  have h : 0 < 1-δ := by linarith
  field_simp
  ring

end QV.RayProportion
