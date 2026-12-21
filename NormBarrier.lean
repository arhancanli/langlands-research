import NormChoice

/-! Exact limitations of the two-parameter expression. -/
noncomputable section
namespace QV.NormBarrier
open QV.NormDetector QV.NormChoice

variable {x y h d l b : ℝ}

theorem no_better_cutoff (hl : 3 ≤ l) (hh : 0 < h) (hd : 0 < d)
    (hs : flexible l h d x y < 1) : slow l h < d := by
  rw [flexible,max_lt_iff,max_lt_iff] at hs
  have hx : 1 ≤ fixedCost l x := le_trans (le_max_left _ _) (le_max_left _ _)
  rw [slow,div_lt_iff₀ hh]
  rcases le_total y h with hy|hy
  · linarith only [hs.2,hx,mul_le_mul_of_nonneg_left hy hd.le]
  have hp := hh.trans_le hy
  let d' := (fixedCost l y-1)/y
  have hn : d' < d := (div_lt_iff₀ hp).mpr (by linarith [hs.1.2])
  have hz : fixedCost l 0 - d'*0 ≤ 1 := by
    simp only [fixedCost,mul_zero,div_eq_mul_inv,zero_mul,sub_zero,add_zero]
    simp only [max_le_iff]
    have hw : 2*l⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0<l)]
      linarith
    have hm : 0 ≤ l⁻¹ := inv_nonneg.mpr (by linarith)
    exact ⟨⟨le_rfl,zero_le_one⟩,by linarith,hw⟩
  have he : fixedCost l y-d'*y ≤ 1 := by
    dsimp [d']
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  linarith only [convex hh.le hy hz he, mul_lt_mul_of_pos_right hn hh]

theorem cutoff_iff (hl : 3 ≤ l) (hh : 1/2 ≤ h) (hd : 0 < d) :
    (∃ x y, 0 ≤ x ∧ x ≤ y ∧ flexible l h d x y < 1) ↔ slow l h < d := by
  constructor
  · rintro ⟨x,y,_,_,hs⟩
    exact no_better_cutoff hl (by linarith) hd hs
  intro hs
  refine ⟨1/2,h,by norm_num,hh,?_⟩
  rw [slow,div_lt_iff₀ (by linarith : 0 < h)] at hs
  rw [flexible,power_cut hl,max_lt_iff,max_lt_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem plateau_optimal (hd : 0 < d) (hb : d ≤ 1) (b h y : ℝ) :
    (b + max b h)/(2-d)*(1-d) ≤
      max (max b y - d*y) ((max b x + max b h - d*y)/2) := by
  let t := (b + max b h)/(2-d)
  have he : t*(2-d) = b + max b h := div_mul_cancel₀ _ (by linarith)
  change t*(1-d) ≤ _
  rcases le_total t y with ht|ht
  · apply le_trans _ (le_max_left _ _)
    linarith only [le_max_right b y,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb)]
  · apply le_trans _ (le_max_right _ _)
    linarith only [he,le_max_left b x,mul_le_mul_of_nonneg_left ht hd.le]

theorem sextic_value : flexible 6 1 (2/3) (5/7) (11/7) = 25/42 := by
  norm_num [flexible,fixedCost,max_def]

theorem sextic_optimal (x y : ℝ) : 25/42 ≤ flexible 6 1 (2/3) x y := by
  let R := flexible 6 1 (2/3) x y
  have hu : flexible 6 1 (2/3) x y ≤ R := le_rfl
  rw [flexible,max_le_iff,max_le_iff] at hu
  have hx : 1-1/6+2*x/6 ≤ fixedCost 6 x :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hy : 2/6+(1-1/6)*y ≤ fixedCost 6 y :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have he : fixedCost 6 1 = 7/6 := by norm_num [fixedCost,max_def]
  change 25/42 ≤ R
  linarith only [hx,hy,he,hu.1.1,hu.1.2,hu.2]

end QV.NormBarrier
