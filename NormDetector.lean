import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exponent choices after grouping ideal coefficients by relative norm. -/
noncomputable section
namespace QV.NormDetector

def primeCost (x : ℝ) := max 2 x
def fixedCost (l x : ℝ) :=
  max (max 1 x) (max (1-1/l+2*x/l) (2/l+(1-1/l)*x))
def primeCut (h d : ℝ) := (2 + primeCost h)/(2-d)
def primeRate (h d : ℝ) := primeCut h d*(1-d)
def fixedRate (l h d : ℝ) := max (1-d/2) ((1+fixedCost l h-d*h)/2)
def slow (l h : ℝ) := (fixedCost l h-1)/h

variable {x y h d l : ℝ}

theorem cut_ge (hd : 0 ≤ d) (hb : d ≤ 1) (h : ℝ) :
    2 ≤ primeCut h d := by
  unfold primeCut primeCost
  rw [le_div_iff₀ (by linarith : 0 < 2-d)]
  linarith [le_max_left (2:ℝ) h]

theorem cut_exact (hb : d ≤ 1) (h : ℝ) :
    primeCut h d * (2-d) = 2 + primeCost h :=
  div_mul_cancel₀ _ (by linarith)

theorem prime_initial (hx : 2 ≤ x) (hy : x ≤ primeCut h d) (hb : d ≤ 1) :
    primeCost x - d*x ≤ primeRate h d := by
  unfold primeCost primeRate
  rw [max_eq_right hx]
  nlinarith only [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hb)]

theorem prime_integral (hb : d ≤ 1) (h : ℝ) :
    (primeCost 2 + primeCost h - d*primeCut h d)/2 = primeRate h d := by
  rw [show primeCost 2 = 2 from max_self 2]
  unfold primeRate
  nlinarith only [cut_exact hb h]

theorem prime_threshold (hb : d ≤ 1) (h : ℝ) :
    primeRate h d < 2 ↔ primeCost h*(1-d) < 2 := by
  unfold primeRate
  have hp : 0 < 2-d := by linarith
  rw [← mul_lt_mul_iff_left₀ hp]
  have hx := congrArg (fun z : ℝ => z*(1-d)) (cut_exact hb h)
  constructor <;> intro hh <;> nlinarith only [hx,hh]

theorem degree_threshold (he : 2 ≤ h) (hb : d ≤ 1) :
    primeRate h d < 2 ↔ h*(1-d) < 2 := by
  rw [prime_threshold hb,primeCost,max_eq_right he]

theorem small_degree (he : h ≤ 2) (hd : 0 < d) (hb : d ≤ 1) :
    primeRate h d < 2 := by
  rw [prime_threshold hb,primeCost,max_eq_left he]
  linarith

theorem power_cut (hl : 3 ≤ l) :
    fixedCost l (1/2) = 1 := by
  have hp : 0 < l := by linarith
  have h1 : 1-1/l+2*(1/2)/l ≤ 1 := by field_simp; linarith
  have h2 : 2/l+(1-1/l)*(1/2) ≤ 1 := by field_simp; linarith
  unfold fixedCost
  rw [max_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),max_eq_left (max_le h1 h2)]

theorem power_threshold (hh : 0 < h) (hd : 0 < d) :
    fixedRate l h d < 1 ↔ slow l h < d := by
  rw [fixedRate,max_lt_iff,slow,div_lt_iff₀ hh]
  constructor
  · rintro ⟨_,h1⟩; linarith
  · intro hs; constructor <;> linarith

theorem max_affine {a b R : ℝ} (h0 : 1/2 ≤ x) (h1 : x ≤ h)
    (hi : a*(1/2)+b ≤ R) (ho : a*h+b ≤ R) : a*x+b ≤ R := by
  rcases le_total 0 a with ha|ha
  · nlinarith only [ho,mul_le_mul_of_nonneg_left h1 ha]
  · nlinarith only [hi,mul_le_mul_of_nonpos_left h0 ha]

theorem power_initial (hl : 3 ≤ l) (h0 : 1/2 ≤ x) (h1 : x ≤ h)
    (hs : slow l h ≤ d) :
    fixedCost l x - d*x ≤ fixedRate l h d := by
  have hi : fixedCost l (1/2) - d*(1/2) ≤ fixedRate l h d := by
    rw [power_cut hl,mul_one_div]
    exact le_max_left _ _
  have he : fixedCost l h - d*h ≤ 1 := by
    rw [slow,div_le_iff₀ (by linarith : 0 < h)] at hs
    linarith
  have ho : fixedCost l h - d*h ≤ fixedRate l h d :=
    le_trans (by linarith : _ ≤ (1 + fixedCost l h - d*h)/2) (le_max_right _ _)
  unfold fixedCost at hi ho ⊢
  simp only [← max_sub_sub_right, max_le_iff] at hi ho ⊢
  have ht (a b : ℝ) (hi : a*(1/2)+b - d*(1/2) ≤ fixedRate l h d)
      (ho : a*h+b-d*h ≤ fixedRate l h d) : a*x+b-d*x ≤ fixedRate l h d := by
    have hh := max_affine (R:=fixedRate l h d) (a:=a-d) (b:=b) h0 h1 (by linarith) (by linarith)
    linarith
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa using ht 0 1 (by simpa using hi.1.1) (by simpa using ho.1.1)
  · simpa using ht 1 0 (by simpa using hi.1.2) (by simpa using ho.1.2)
  · have hh := ht (2/l) (1-1/l) (by rw [div_mul_eq_mul_div]; linarith [hi.2.1]) (by rw [div_mul_eq_mul_div]; linarith [ho.2.1])
    rw [div_mul_eq_mul_div] at hh
    linarith
  · have hh := ht (1-1/l) (2/l) (by linarith [hi.2.2]) (by linarith [ho.2.2])
    linarith

end QV.NormDetector
