import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From absolute row sums of a complex Gram matrix to a large sieve. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace QV.NormSieve

variable {ι κ : Type*}

def energy (s : Finset ι) (a : ι → ℂ) : ℝ := ∑ i ∈ s, ‖a i‖^2
def eval (s : Finset ι) (A : κ → ι → ℂ) (c : ι → ℂ) (j : κ) : ℂ :=
    ∑ i ∈ s, c i*A j i
def dual (t : Finset κ) (A : κ → ι → ℂ) (b : κ → ℂ) (i : ι) : ℂ :=
    ∑ j ∈ t, conj (b j)*A j i
def gram (s : Finset ι) (A : κ → ι → ℂ) (j k : κ) : ℂ :=
    ∑ i ∈ s, A j i*conj (A k i)

variable (s : Finset ι) (t : Finset κ) (A : κ → ι → ℂ)

theorem energy_nonneg (c : ι → ℂ) : 0 ≤ energy s c :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_norm (c : ι → ℂ) :
    energy s c = ‖∑ i ∈ s, c i * conj (c i)‖ := by
  have he : (∑ i ∈ s, c i * conj (c i)) = (energy s c : ℂ) := by
    simp [energy,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg s c)]

theorem gram_symm (j k : κ) : ‖gram s A j k‖ = ‖gram s A k j‖ := by
  rw [← Complex.norm_conj (gram s A j k)]
  congr 1
  simp [gram,mul_comm]

theorem dual_identity (b : κ → ℂ) :
    energy s (dual t A b) =
     ‖∑ j ∈ t, ∑ k ∈ t, conj (b j)*b k*gram s A j k‖ := by
  rw [energy_norm]
  congr 1
  unfold dual gram
  simp only [map_sum,map_mul, starRingEnd_apply,star_star]
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro i hi
  ring

variable {s t A} {B : ℝ}

theorem dual_bound (hG : ∀ j ∈ t, ∑ k ∈ t, ‖gram s A j k‖ ≤ B) (b : κ → ℂ) :
    energy s (dual t A b) ≤ B*energy t b := by
  let term (j k : κ) := ‖b j‖^2 * ‖gram s A j k‖
  have hsum : (∑ j ∈ t, ∑ k ∈ t, term j k) ≤ B*energy t b := by
    unfold energy term
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hG j hj) (sq_nonneg _)
  have hx : energy s (dual t A b) ≤
      ∑ j ∈ t, ∑ k ∈ t, ((term j k + term k j)/2) := by
    rw [dual_identity]
    apply norm_sum_le_of_le
    intro j _
    apply norm_sum_le_of_le
    intro k _
    dsimp [term]
    rw [norm_mul,norm_mul,Complex.norm_conj,gram_symm s A k j]
    nlinarith only [mul_nonneg (sq_nonneg (‖b j‖ - ‖b k‖)) (norm_nonneg (gram s A j k))]
  have hj : (∑ j ∈ t, ∑ k ∈ t, term k j) ≤ B*energy t b := by
    rw [sum_comm]; exact hsum
  simp only [← sum_div, sum_add_distrib] at hx
  linarith

theorem large_sieve (hb : 0 ≤ B) (hG : ∀ j ∈ t, ∑ k ∈ t, ‖gram s A j k‖ ≤ B) (c : ι → ℂ) :
    energy t (eval s A c) ≤ B*energy s c := by
  let b := eval s A c
  have hp : energy t b = ‖∑ i ∈ s, c i * dual t A b i‖ := by
    rw [energy_norm]
    congr 1
    unfold dual
    simp only [mul_sum]
    rw [sum_comm (s:=s)]
    apply sum_congr rfl
    intro j _
    change (∑ i ∈ s, c i*A j i)*conj (b j) = _
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hx : energy t b ^ 2 ≤ energy s c * energy s (dual t A b) := by
    rw [hp]
    apply le_trans _ (sum_mul_sq_le_sq_mul_sq s (fun i => ‖c i‖) (fun i => ‖dual t A b i‖))
    apply pow_le_pow_left₀ (norm_nonneg _) _
    apply norm_sum_le_of_le
    intro i _
    exact (norm_mul _ _).le
  have hu := hx.trans (mul_le_mul_of_nonneg_left (dual_bound hG b) (energy_nonneg s c))
  change energy t b ≤ _
  rcases (energy_nonneg t b).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg hb (energy_nonneg s c)
  · exact le_of_mul_le_mul_right (by nlinarith only [hu] : energy t b * energy t b ≤
      B * energy s c * energy t b) h

end QV.NormSieve
