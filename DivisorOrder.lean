import DivisorEnergy

/-! Equality in the individual bound and the residual integer margin. -/
noncomputable section
open Finset CategoryTheory Module
namespace QV.Divisor

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem pos_one {f : A → ℂ} (ht : Positive f) : 0 ≤ (f 0).re := by
  choose r hr he using ht
  have hh := recover f 0
  simp only [neg_zero,AddChar.map_zero_eq_one,mul_one,he,← Complex.ofReal_sum] at hh
  have hs := congrArg Complex.re hh
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,
    sub_zero] at hs
  apply nonneg_of_mul_nonneg_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=A)) : (0:ℝ)< Fintype.card A)
  rw [← hs]
  exact sum_nonneg (fun i _ => hr i)

variable {G ι : Type} [Group G] [Fintype ι]
variable (V : ι → FDRep ℂ G) (a : ι → ℤ)

def degree : ℤ := ∑ i, a i * (finrank ℂ (V i) : ℤ)

theorem at_one : value V a 1 = (degree V a:ℂ) := by
  simp [degree,value]

variable {V a} [Fintype G]

theorem deg_nonneg (ht : OnCycles (value V a)) : 0 ≤ degree V a := by
  let := cyc (1:G)
  let := Fintype.ofFinite (Subgroup.zpowers (1:G))
  have hh : 0 ≤ (value V a 1).re := pos_one (ht 1)
  rw [at_one,Complex.intCast_re] at hh
  exact_mod_cast hh

theorem norm_deg (ht : OnCycles (value V a)) : ‖value V a 1‖ = degree V a := by
  rw [at_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact_mod_cast deg_nonneg ht

variable [∀ i, Simple (V i)]

theorem square_count (hV : Separated V) (ht : OnCycles (value V a)) :
    ∑ i, a i ^ 2 ≤ degree V a ^ 2 := by
  have hp := bound hV ht
  rw [norm_deg ht] at hp
  exact_mod_cast hp

theorem individual (hV : Separated V) (ht : OnCycles (value V a)) (i : ι) :
    |a i| ≤ degree V a := by
  have hp := one_bound hV ht i
  rw [norm_deg ht] at hp
  exact_mod_cast hp

theorem rigidity (hV : Separated V) (ht : OnCycles (value V a)) (i : ι)
    (hz : 0 < degree V a) (he : |a i| = degree V a) :
    a i = degree V a ∧ finrank ℂ (V i) = 1 ∧ ∀ j, j ≠ i → a j = 0 := by
  classical
  have hb := square_count hV ht
  rw [← add_sum_erase _ _ (mem_univ i),← he,sq_abs] at hb
  have hv (j : ι) (hj : j ≠ i) : a j = 0 := by
    have hs := single_le_sum (f:=fun k => a k^2) (fun k _ => sq_nonneg _)
      (mem_erase.mpr ⟨hj,mem_univ j⟩ : j ∈ univ.erase i)
    nlinarith only [hs,hb]
  have hd : degree V a = a i * (finrank ℂ (V i) : ℤ) := by
    rw [degree,sum_eq_single_of_mem i (mem_univ _)]
    exact fun j _ hj => by rw [hv j hj,zero_mul]
  have hp : 0 < a i := by
    by_contra! ha
    exact hz.not_ge (hd.le.trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)))
  rw [abs_of_pos hp] at he
  refine ⟨he,?_,hv⟩
  have heq : (finrank ℂ (V i) : ℤ) = 1 := by
    apply mul_left_cancel₀ hp.ne'
    rw [← hd,mul_one,he]
  exact_mod_cast heq

theorem margin (hV : Separated V) (ht : OnCycles (value V a)) (i : ι)
    (hi : 1 < finrank ℂ (V i)) (hz : 0 < degree V a) :
    |a i| + 1 ≤ degree V a := by
  have hne : |a i| ≠ degree V a := fun h => hi.ne' (rigidity hV ht i hz h).2.1
  have hb := individual hV ht i
  omega

theorem simple_degree (hV : Separated V) (ht : OnCycles (value V a)) (i : ι)
    (hi : 1 < finrank ℂ (V i)) (hz : degree V a ≤ 1) : a i = 0 := by
  apply abs_nonpos_iff.mp
  by_cases he : 0 < degree V a
  · have := margin hV ht i hi he
    omega
  have := individual hV ht i
  omega

end QV.Divisor
