import ArthurFilter

noncomputable section
namespace QV.Arthur
open Finset
open scoped ComplexConjugate
variable {ι κ : Type*} {E : Finset ι} {B : Finset κ} {z : ι → ℂ} {y : κ → ℂ}
  {A b δ : ℝ} {M : ℕ}

def shifted (B : Finset κ) (y : κ → ℂ) (x : ℂ) := conj x ^ B.card * diff B y x

theorem shifted_wave (hz : ∀ i ∈ E, ‖z i‖=1) (m : ℕ) :
    wave E z (fun i => shifted B y (z i)) (m+B.card) =
      wave E z (fun i => diff B y (z i)) m := by
  apply sum_congr rfl
  intro i hi
  simp only [shifted, pow_add]
  calc
    _ = ((conj (z i))^B.card*z i^B.card)*(diff B y (z i)*z i^m) := by ring
    _ = _ := by rw [downshift (hz i hi),one_mul]

theorem energy (hz : ∀ i ∈ E, ‖z i‖=1) :
    wave E z (fun i => rev B y (z i) * shifted B y (z i)) 0 =
      ((∑ i ∈ E, ‖diff B y (z i)‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  simp only [shifted, pow_zero, mul_one]
  rw [← mul_assoc, rev_eq _ (hz i hi), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem energy_le (hA : 1 ≤ A) (hb : 1 ≤ b) (hscale : A + 2*b ≤ A*b)
    (hδ : 0 ≤ δ) (hz : ∀ i ∈ E, ‖z i‖=1) (hy : ∀ j ∈ B, ‖y j‖=1)
    (h : ∀ k, M ≤ k → k < M + E.card + B.card →
       ‖signal E z k - signal B y k‖ ≤ δ) :
    (∑ i ∈ E, ‖diff B y (z i)‖^2) ≤ δ * 4^B.card * A^E.card * b^(M+B.card) := by
  have hw (k : ℕ) (hk : M+B.card ≤ k) (hk' : k < M+B.card+E.card) :
      ‖wave E z (fun i => shifted B y (z i)) k‖ ≤ 2 ^ B.card * δ := by
    have hf := filtered (n:=k-B.card) hy
      (fun j hj hj' => h j (by omega) (by omega))
    rw [vanish, sub_zero] at hf
    rw [show k = k-B.card+B.card by omega, shifted_wave hz]
    exact hf
  have he (k : ℕ) (_hk : 0 ≤ k) (hk' : k ≤ 0+B.card) :
      ‖wave E z (fun i => shifted B y (z i)) k‖ ≤
        2^B.card * δ * A^E.card * b^(M+B.card) := by
    refine (backwards (n:=k) hA hb hscale (by positivity) hz hw (by omega)).trans ?_
    have hA0 : 0 ≤ A := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.sub_le _ _)) (by positivity)
  have ht := terminal hy he
  rw [energy hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht
  refine ht.trans_eq ?_
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

theorem fixed_contradiction (hA : 1 ≤ A) (hb : 1 ≤ b) (hscale : A + 2*b ≤ A*b)
    (hδ : 0 ≤ δ) (hz : ∀ i ∈ E, ‖z i‖=1) (hy : ∀ j ∈ B, ‖y j‖=1)
    (h : ∀ k, M ≤ k → k < M + E.card + B.card →
       ‖signal E z k - signal B y k‖ ≤ δ)
    (hsmall : δ * 4^B.card * A^E.card * b^(M+B.card) < 1)
    (hgap : 1 ≤ ‖diff B y 1‖) {i : ι} (hi : i ∈ E) : z i ≠ 1 := by
  intro hfix
  have he := (energy_le hA hb hscale hδ hz hy h).trans_lt hsmall
  have hle := single_le_sum (f:=fun i => ‖diff B y (z i)‖^2)
    (fun _ _ => sq_nonneg _) hi
  have hlt := hle.trans_lt he
  rw [hfix] at hlt
  nlinarith

end QV.Arthur
