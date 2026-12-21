import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! From analytic approximations on a shrinking disc to a root-exponential
Taylor estimate at the full radius. Analyticity of the target at that radius
is never assumed. -/
noncomputable section
open Complex Metric Set
namespace QV.Vertical
variable {f g : ℂ → ℂ} {R b A B c N : ℝ} {z : ℂ}

def scaled (f : ℂ → ℂ) (z : ℂ) (R : ℝ) (n : ℕ) :=
  ‖iteratedDeriv n f z‖ * R^n / n.factorial

lemma cauchy (n : ℕ) (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall z (R*Real.exp b)))
    (h : ∀ w ∈ closedBall z (R*Real.exp b), ‖f w‖ ≤ Real.exp B) :
    scaled f z R n ≤ Real.exp (B - n*b) := by
  have hp : 0 < R * Real.exp b := by positivity
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hh := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hp
    (hf.diffContOnCl_ball (Subset.rfl)) (fun w hw => h w (sphere_subset_closedBall hw))
  unfold scaled
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le n)) hn.le).trans_eq ?_
  rw [mul_pow, Real.exp_sub, Real.exp_nat_mul]
  field_simp

theorem two_scales (n : ℕ) (hr : 0 < R) {a : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f (closedBall z (R*Real.exp a)))
    (hg : DifferentiableOn ℂ g (closedBall z (R*Real.exp b)))
    (hi : ∀ w ∈ closedBall z (R*Real.exp a), ‖f w - g w‖ ≤ Real.exp A)
    (ho : ∀ w ∈ closedBall z (R*Real.exp b), ‖g w‖ ≤ Real.exp B) :
    scaled f z R n ≤ Real.exp (A - n*a) + Real.exp (B - n*b) := by
  have hs : closedBall z (R*Real.exp a) ⊆ closedBall z (R*Real.exp b) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr.le)
  have hd : DifferentiableOn ℂ (f-g) (closedBall z (R*Real.exp a)) :=
    hf.sub (hg.mono hs)
  refine le_trans ?_ (add_le_add (cauchy n hr hd hi) (cauchy n hr hg ho))
  have h1 := hf.analyticAt (closedBall_mem_nhds z (by positivity))
  have h2 := hg.analyticAt (closedBall_mem_nhds z (by positivity))
  unfold scaled
  rw [iteratedDeriv_sub h1.contDiffAt h2.contDiffAt, ← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ _) (by positivity)) (by positivity)

theorem root_decay (n : ℕ) (hr : 0 < R) (hn : 0 < N)
    (hb : 0 ≤ b)
    (hlo : B*N^2 + c*N/2 ≤ n*b) (hhi : (n:ℝ) ≤ c*N^3/2)
    (hf : DifferentiableOn ℂ f (closedBall z (R*Real.exp (-(1/N^2)))))
    (hg : DifferentiableOn ℂ g (closedBall z (R*Real.exp b)))
    (hi : ∀ w ∈ closedBall z (R*Real.exp (-(1/N^2))), ‖f w - g w‖ ≤ Real.exp (-c*N))
    (ho : ∀ w ∈ closedBall z (R*Real.exp b), ‖g w‖ ≤ Real.exp (B*N^2)) :
    scaled f z R n ≤ 2 * Real.exp (-c*N/2) := by
  have hab : -(1/N^2) ≤ b := le_trans (neg_nonpos.mpr (by positivity)) hb
  refine (two_scales n hr hab hf hg hi ho).trans ?_
  rw [two_mul]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · have hh : (n:ℝ)/N^2 ≤ c*N/2 := by
      rw [div_le_iff₀ (by positivity)]
      convert hhi using 1
      ring
    linarith [show (n:ℝ)* -(1/N^2) = -(n/N^2) by ring]
  · linarith

end QV.Vertical
