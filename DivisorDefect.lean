import DivisorOrder

/-! Eliminate the other coefficients from the two order inequalities. -/
noncomputable section
open Finset CategoryTheory Module
namespace QV.Divisor

theorem residual {ι : Type*} [Fintype ι] (d a : ι → ℝ) (i : ι) :
    ((∑ j, d j * a j) - d i * a i)^2 ≤
      ((∑ j, d j^2) - d i^2) * ((∑ j, a j^2) - a i^2) := by
  classical
  rw [← sum_erase_eq_sub (mem_univ i), ← sum_erase_eq_sub (mem_univ i),
      ← sum_erase_eq_sub (mem_univ i)]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι]
variable {V : ι → FDRep ℂ G} {a : ι → ℤ} [∀ i, Simple (V i)]
def dim (V : ι → FDRep ℂ G) (i : ι) : ℝ := finrank ℂ (V i)

theorem defect (hV : Separated V) (ht : OnCycles (value V a))
    (S : Finset G) (hv : ∀ g, g ∉ S → value V a g = 0)
    (i : ι) {P : ℝ} (hp : ∑ j, (dim V j)^2 = P) :
    ((degree V a:ℝ) - dim V i * a i)^2 ≤ (P - (dim V i)^2) *
      ((S.card:ℝ) / Nat.card G * (degree V a:ℝ)^2 - (a i:ℝ)^2) := by
  have hh := supported hV ht S hv
  rw [norm_deg ht] at hh
  have hg : (0:ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have he : ∑ j, (a j:ℝ)^2 ≤ (S.card:ℝ) / Nat.card G * (degree V a:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm]
    exact hh
  have hj : 0 ≤ P - (dim V i)^2 :=
    sub_nonneg.mpr (hp ▸ single_le_sum (f:=fun j => (dim V j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have hd : ∑ j, dim V j * a j = (degree V a:ℝ) := by
    simp [degree,dim,mul_comm]
  have hs := residual (dim V) (fun j => (a j:ℝ)) i
  rw [hd,hp] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) hj)

theorem disc {D A Z P q : ℝ} (hp : 0 ≤ P)
    (h : (Z-D*A)^2 ≤ (P-D^2)*(q*Z^2-A^2)) :
    (P*A-D*Z)^2 ≤ (P-D^2)*(P*q-1)*Z^2 := by
  linarith only [mul_le_mul_of_nonneg_left h hp]

theorem fixed_order_limit {D A Z P q : ℝ} (hp : 0 ≤ P)
    (h : (Z-D*A)^2 ≤ (P-D^2)*(q*Z^2-A^2))
    (hc : P*q = 1) : P*A = D*Z := by
  have hs := disc hp h
  rw [hc,sub_self,mul_zero,zero_mul] at hs
  nlinarith only [hs]

theorem pole_loss {D A Z P q c : ℝ} (hp : 0 < P) (hz : 0 ≤ Z)
    (h : (Z-D*A)^2 ≤ (P-D^2)*(q*Z^2-A^2))
    (hc : 0 ≤ D+c*P) (hh : (P-D^2)*(P*q-1) ≤ (D+c*P)^2) :
    -A ≤ c*Z := by
  have h1 := (disc hp.le h).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg Z))
  rw [← mul_pow,← neg_sq (P*A-D*Z)] at h1
  have h2 := le_of_sq_le_sq h1 (mul_nonneg hc hz)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h2]

end QV.Divisor
