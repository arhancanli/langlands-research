import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Recover a full Weil spectrum from an extremal trace. -/
namespace QV.Triples
open Finset
variable {ι : Type*} {r : ℝ} {z : ι → ℂ} {S : Finset ι}

theorem trace_max (hn : ∀ i ∈ S, ‖z i‖ = r)
    (ht : (∑ i ∈ S, z i).re = S.card * r) : ∀ i ∈ S, z i = r := by
  have hnon (i : ι) (hi : i ∈ S) : 0 ≤ r-(z i).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hn i hi))
  have he : (∑ i ∈ S, (r-(z i).re))=0 := by
    rw [sum_sub_distrib, ← Complex.re_sum, ht, sum_const, nsmul_eq_mul, sub_self]
  intro i hi
  have hre := (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnon).mp he i hi)).symm
  have heq := Complex.sq_norm (z i)
  rw [hn i hi,Complex.normSq_apply,hre] at heq
  apply Complex.ext
  · exact hre
  · rw [Complex.ofReal_im]
    exact eq_zero_of_pow_eq_zero (show (z i).im ^ 2 = 0 by nlinarith)

theorem trace_min (hn : ∀ i ∈ S, ‖z i‖ = r)
    (ht : (∑ i ∈ S, z i).re = -(S.card * r)) : ∀ i ∈ S, z i = -(r : ℂ) := by
  have h := trace_max (S := S) (z := fun i => -z i) (r := r)
    (fun i hi => by rw [norm_neg,hn i hi])
    (by rw [sum_neg_distrib,Complex.neg_re,ht,neg_neg])
  intro i hi
  simpa using congrArg Neg.neg (h i hi)

theorem genus_two_order (z : Fin 4 → ℂ) (hn : ∀ i, ‖z i‖ = 13)
    (hct : 2*(∑ i, z i).re = 184-80) (u : ℂ) :
    (∏ i, (1-z i*u))=(1-13*u)^4 := by
  have h := trace_max (z := z) (S := univ) (r := 13)
    (fun i _ => hn i) (by rw [card_univ,Fintype.card_fin]; push_cast; linarith)
  have hh (i : Fin 4) : z i = 13 := by simpa using h i (mem_univ i)
  simp [hh]

end QV.Triples
