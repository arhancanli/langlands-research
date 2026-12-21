import NormSelect
import NormDetector
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Two ways for an index to be detected. The finite estimates allow
any nonnegative loss in the logarithm, common to all blocks. -/
noncomputable section
namespace QV.NormCount
open Real Finset QV.NormSieve QV.NormDetector

variable {κ : Type*} {t : Finset κ} {f g : κ → ℂ}
variable {r d y h u L R H B l : ℝ}

theorem single (hu : 0 ≤ u)
    (ht : ∀ j ∈ t, exp (d*r*u-L) ≤ ‖f j‖ ^ 2)
    (hf : energy t f ≤ exp (B*u+L))
    (ha : B-d*r ≤ R) :
    (t.card : ℝ) ≤ exp (R*u+2*L) := by
  have hb := count_single ht hf
  apply le_trans ((le_div_iff₀ (exp_pos _)).mpr hb)
  rw [← Real.exp_sub,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha hu]

theorem joint (hu : 0 ≤ u)
    (ht : ∀ j ∈ t, exp (d*y*u/2-L) ≤ ‖f j‖ * ‖g j‖)
    (hf : energy t f ≤ exp (B*u+L))
    (hg : energy t g ≤ exp (H*u+L))
    (ha : (B+H-d*y)/2 ≤ R) :
    (t.card : ℝ) ≤ exp (R*u+2*L) := by
  have hb := count_joint ht (exp_pos _).le hf hg
  have hp : ((t.card:ℝ)*exp (d*y*u/2-L)) ≤ exp ((B*u+L+ (H*u+L))/2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp _), ← Real.exp_add,add_halves,Real.exp_add]
    exact hb
  apply le_trans ((le_div_iff₀ (exp_pos _)).mpr hp)
  rw [← Real.exp_sub,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha hu]

def Detected (t : Finset κ) (f g : κ → ℂ) (d r y u L B H J : ℝ) : Prop :=
    ((∀ j ∈ t, exp (d*r*u-L) ≤ ‖f j‖ ^ 2) ∧ energy t f ≤ exp (B*u+L)) ∨
    ((∀ j ∈ t, exp (d*y*u/2-L) ≤ ‖f j‖ * ‖g j‖) ∧
       energy t f ≤ exp (H*u+L) ∧ energy t g ≤ exp (J*u+L))

theorem prime_block (hu : 0 ≤ u) (hd : d ≤ 1)
    (hx : 2 ≤ r) (hy : r ≤ primeCut h d)
    (ht : Detected t f g d r (primeCut h d) u L (primeCost r) (primeCost 2) (primeCost h)) :
    (t.card : ℝ) ≤ exp (primeRate h d*u+2*L) := by
  rcases ht with ⟨ht,hf⟩ | ⟨ht,hf,hg⟩
  · exact single hu ht hf (prime_initial hx hy hd)
  · exact joint hu ht hf hg (prime_integral hd h).le

theorem fixed_block (hu : 0 ≤ u) (hl : 3 ≤ l) (hs : slow l h ≤ d)
    (hx : 1/2 ≤ r) (hy : r ≤ h)
    (ht : Detected t f g d r h u L (fixedCost l r) (fixedCost l (1/2)) (fixedCost l h)) :
    (t.card : ℝ) ≤ exp (fixedRate l h d*u+2*L) := by
  rcases ht with ⟨ht,hf⟩ | ⟨ht,hf,hg⟩
  · exact single hu ht hf (power_initial hl hx hy hs)
  · apply joint hu ht hf hg
    rw [power_cut hl]
    exact le_max_right _ _

end QV.NormCount
