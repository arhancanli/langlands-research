import DivisorChar
import DivisorLocal

/-! Support-sensitive Heilbronn bounds from actual character orthogonality. -/
noncomputable section
open Finset CategoryTheory
namespace QV.Divisor

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι]
variable {V : ι → FDRep ℂ G} {a : ι → ℤ}
variable [∀ i, Simple (V i)]

theorem supported (hV : Separated V) (ht : OnCycles (value V a))
    (S : Finset G) (hv : ∀ g, g ∉ S → value V a g = 0) :
    (Nat.card G:ℝ) * ∑ i, (a i : ℝ)^2 ≤ S.card * ‖value V a 1‖^2 := by
  classical
  have hn : 0 ≤ (Nat.card G:ℝ)*∑ i, (a i : ℝ)^2 := by positivity
  have he : (Nat.card G:ℝ)*∑ i, (a i : ℝ)^2 = ‖∑ g, value V a g * value V a g⁻¹‖ := by
    rw [parseval V a hV]
    conv_lhs => rw [← abs_of_nonneg hn,← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rfl
  have hsub : (∑ g ∈ S, value V a g * value V a g⁻¹) =
      ∑ g, value V a g * value V a g⁻¹ :=
    sum_subset (subset_univ _) (fun g _ hg => by rw [hv g hg,zero_mul])
  rw [he,← hsub,← nsmul_eq_mul,← sum_const]
  apply norm_sum_le_of_le
  intro g _
  rw [norm_mul,sq]
  exact mul_le_mul (height ht g) (height ht g⁻¹) (norm_nonneg _) (norm_nonneg _)

theorem bound (hV : Separated V) (ht : OnCycles (value V a)) :
    ∑ i, (a i:ℝ)^2 ≤ ‖value V a 1‖^2 := by
  have hp : (0:ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hb := supported hV ht univ (fun g hg => (hg (mem_univ _)).elim)
  rw [card_univ,Fintype.card_eq_nat_card] at hb
  exact le_of_mul_le_mul_left hb hp

theorem one_bound (hV : Separated V) (ht : OnCycles (value V a)) (i : ι) :
    |(a i:ℝ)| ≤ ‖value V a 1‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  exact (single_le_sum (f:=fun j => (a j:ℝ)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans (bound hV ht)

theorem thin_support (hV : Separated V) (ht : OnCycles (value V a))
    (S : Finset G) (hv : ∀ g, g ∉ S → value V a g = 0)
    (hs : S.card < Nat.card G) (hz : 0 < ‖value V a 1‖) :
    ∑ i, (a i:ℝ)^2 < ‖value V a 1‖^2 := by
  have hp : 0 < (Nat.card G:ℝ) := by exact_mod_cast Nat.card_pos
  apply lt_of_mul_lt_mul_left _ hp.le
  exact (supported hV ht S hv).trans_lt (mul_lt_mul_of_pos_right
    (by exact_mod_cast hs) (sq_pos_of_pos hz))

theorem zero_order (hV : Separated V) (ht : OnCycles (value V a))
    (hz : value V a 1 = 0) (i : ι) : a i = 0 := by
  have hh := one_bound hV ht i
  rw [hz,norm_zero,abs_nonpos_iff] at hh
  exact_mod_cast hh

end QV.Divisor
