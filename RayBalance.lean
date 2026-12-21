import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Balancing arbitrary field elements archimedeanly by a genuine global unit. -/
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem InfinitePlace Finset
namespace QV.RayBalance

theorem reduce (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : logSpace K,
      ∃ u : (𝓞 K)ˣ, ∀ w, |(logEmbedding K (Additive.ofMul u) + x) w| ≤ C := by
  classical
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨max C 0, le_max_right _ _,fun x => ?_⟩
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  have hv' : v.val ∈ unitLattice K := by
    have he : Submodule.span ℤ (Set.range b) = unitLattice K :=
      Module.Basis.ofZLatticeBasis_span ℝ _ _
    exact he.le v.property
  obtain ⟨u,_,hu⟩ := hv'
  change logEmbedding K u = v.val at hu
  refine ⟨u.toMul, fun w => ?_⟩
  change |(logEmbedding K u + x) w| ≤ _
  rw [hu,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((hC _ hv).trans (le_max_left _ _))

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem place_pos {x : K} (hx : x ≠ 0) (w : InfinitePlace K) : 0 < w x := by
  rw [← norm_embedding_eq]
  exact norm_pos_iff.mpr ((map_ne_zero _).mpr hx)

def mean (x : K) : ℝ :=
  Real.log (↑|Algebra.norm ℚ x|:ℝ) / Module.finrank ℚ K

def centered (x : K) (w : InfinitePlace K) : ℝ :=
  w.mult * (Real.log (w x) - mean x)

theorem mean_total {x : K} (hx : x ≠ 0) : ∑ w, centered x w = 0 := by
  have hne : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  simp only [centered, mul_sub, sum_sub_distrib,← sum_mul,← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, mean]
  rw [mul_div_cancel₀ _ hne,← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
  · simp [Real.log_pow]
  · intro w _
    exact pow_ne_zero _ (place_pos hx w).ne'

theorem shifted {x : K} (hx : x ≠ 0) (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    centered ((u:K)*x) w = w.mult * Real.log (w (u:K)) + centered x w := by
  have hn : mean ((u:K)*x) = mean x := by
    unfold mean
    rw [map_mul,abs_mul,NumberField.Units.norm,one_mul]
  unfold centered
  rw [hn,map_mul,Real.log_mul (pos_at_place _ _).ne' (place_pos hx w).ne']
  ring

theorem last_coordinate (f : InfinitePlace K → ℝ) (hz : ∑ w, f w = 0)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ w, w ≠ w₀ → |f w| ≤ C) :
    ∀ w, f w ≤ (Fintype.card (InfinitePlace K)+1:ℝ)*C := by
  classical
  intro w
  by_cases hw : w = w₀
  · subst w
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hz
    let W := {w : InfinitePlace K // w ≠ w₀}
    have he : f w₀ = ∑ i : W, -f i.val := by
      rw [sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left hz
    rw [he]
    refine le_trans (sum_le_card_nsmul _ _ C (fun i _ => (neg_le_abs _).trans (h i.val i.property))) ?_
    rw [nsmul_eq_mul, card_univ]
    apply mul_le_mul_of_nonneg_right _ hC
    have hc : Fintype.card W ≤ Fintype.card (InfinitePlace K) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact le_trans (Nat.cast_le.mpr hc) (le_add_of_nonneg_right zero_le_one)
  · exact ((le_abs_self _).trans (h w hw)).trans (le_mul_of_one_le_left hC (by simp))

theorem balance (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ x : K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
       ∀ w : InfinitePlace K, w ((u:K)*x) ≤ R * Real.exp (mean x) := by
  classical
  obtain ⟨C,hC,h⟩ := reduce K
  let B : ℝ := (Fintype.card (InfinitePlace K)+1:ℝ)*C
  refine ⟨Real.exp B,Real.exp_pos _,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := h (fun w => centered x w.val)
  have hne : (u : K)*x ≠ 0 := mul_ne_zero (by simp) hx
  have hv (w : InfinitePlace K) (hw : w ≠ w₀) : |centered ((u:K)*x) w| ≤ C := by
    rw [shifted hx]
    exact hu ⟨w,hw⟩
  have hl := last_coordinate _ (mean_total hne) hC hv
  refine ⟨u, fun w => ?_⟩
  rw [← Real.exp_add,← Real.log_le_iff_le_exp (place_pos hne w)]
  have hp : 0 ≤ B := by unfold B; positivity
  have hi := hl w
  rw [centered] at hi
  have e : mean ((u:K)*x) = mean x := by
    unfold mean
    rw [map_mul,abs_mul,NumberField.Units.norm,one_mul]
  rw [e] at hi
  apply sub_le_iff_le_add.mp
  rcases le_total (Real.log (w ((u:K)*x)) - mean x) 0 with h'|h'
  · exact h'.trans hp
  · exact (le_mul_of_one_le_left h' one_le_mult).trans hi

end QV.RayBalance
