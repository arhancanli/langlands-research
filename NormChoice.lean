import NormCount
/-! Extra flexibility of the two cutoffs, including the quadratic case. -/
noncomputable section
namespace QV.NormChoice
open Real Finset QV.NormSieve QV.NormDetector QV.NormCount

variable {κ : Type*} {t : Finset κ} {f g : κ → ℂ}
variable {x y r d h u L R l : ℝ}

def flexible (l h d x y : ℝ) :=
    max (max (fixedCost l x - d*x) (fixedCost l y - d*y))
      ((fixedCost l x + fixedCost l h - d*y)/2)

theorem between {a b : ℝ} (hx : x ≤ r) (hy : r ≤ y)
    (hi : a*x+b ≤ R) (ho : a*y+b ≤ R) : a*r+b ≤ R := by
  rcases le_total 0 a with ha|ha
  · linarith only [ho,mul_le_mul_of_nonneg_left hy ha]
  · linarith only [hi,mul_le_mul_of_nonpos_left hx ha]

theorem convex (hx : x ≤ r) (hy : r ≤ y)
    (hl : fixedCost l x-d*x ≤ R) (hr : fixedCost l y-d*y ≤ R) :
    fixedCost l r-d*r ≤ R := by
  unfold fixedCost at hl hr ⊢
  simp only [← max_sub_sub_right,max_le_iff] at hl hr ⊢
  have ht (a b : ℝ) (hi : a*x+b-d*x ≤ R) (ho : a*y+b-d*y ≤ R) :
      a*r+b-d*r ≤ R := by
    have hh := between (a:=a-d) (b:=b) (R:=R) hx hy (by linarith) (by linarith)
    linarith only [hh]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa using ht 0 1 (by simpa using hl.1.1) (by simpa using hr.1.1)
  · simpa using ht 1 0 (by simpa using hl.1.2) (by simpa using hr.1.2)
  · have hh := ht (2/l) (1-1/l) (by rw [div_mul_eq_mul_div]; linarith [hl.2.1])
        (by rw [div_mul_eq_mul_div]; linarith [hr.2.1])
    rw [div_mul_eq_mul_div] at hh
    linarith only [hh]
  · linarith only [ht (1-1/l) (2/l) (by linarith [hl.2.2]) (by linarith [hr.2.2])]

theorem optimized_block (hu : 0 ≤ u) (hx : x ≤ r) (hy : r ≤ y)
    (ht : Detected t f g d r y u L (fixedCost l r) (fixedCost l x) (fixedCost l h)) :
    (t.card : ℝ) ≤ exp (flexible l h d x y*u+2*L) := by
  rcases ht with ⟨ht,hf⟩ | ⟨ht,hf,hg⟩
  · apply single hu ht hf
    apply convex hx hy
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact joint hu ht hf hg (le_max_right _ _)

def quadCost (x : ℝ) := max 1 x
def quadCut (h d : ℝ) := primeCut (2*h) d/2
def quadRate (h d : ℝ) := primeRate (2*h) d/2

theorem scale (x : ℝ) : primeCost (2*x) = 2*quadCost x := by
  unfold primeCost quadCost
  rcases le_total 1 x with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : 2 ≤ 2*x)]
  · rw [max_eq_left h,max_eq_left (by linarith : 2*x ≤ 2),mul_one]

theorem quad_cut_ge (hd : 0 ≤ d) (hb : d ≤ 1) (h : ℝ) : 1 ≤ quadCut h d := by
  unfold quadCut
  linarith [cut_ge hd hb (2*h)]

theorem quadratic_threshold (hb : d ≤ 1) (h : ℝ) :
    quadRate h d < 1 ↔ quadCost h*(1-d) < 1 := by
  unfold quadRate
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),one_mul,prime_threshold hb,scale]
  constructor <;> intro hs <;> linarith

theorem quadratic_block (hu : 0 ≤ u) (hd : d ≤ 1)
    (hx : 1 ≤ r) (hy : r ≤ quadCut h d)
    (ht : Detected t f g d r (quadCut h d) u L (quadCost r) (quadCost 1) (quadCost h)) :
    (t.card : ℝ) ≤ exp (quadRate h d*u+2*L) := by
  rcases ht with ⟨ht,hf⟩ | ⟨ht,hf,hg⟩
  · apply single hu ht hf
    unfold quadCut at hy
    have ha := prime_initial (x:=2*r) (h:=2*h) (by linarith) (by linarith) hd
    rw [scale] at ha
    unfold quadRate
    linarith only [ha]
  · apply joint hu ht hf hg
    have ha := prime_integral hd (2*h)
    rw [scale,show primeCost 2 = 2 from max_self 2] at ha
    rw [show quadCost 1 = 1 from max_self 1]
    unfold quadRate quadCut
    linarith only [ha]

end QV.NormChoice
