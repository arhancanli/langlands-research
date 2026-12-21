import SupplyCharacter
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Supply
open Finset
def score (z : ℂ) : ℝ := (1 + (z^120).re) / 2

def localMean (q : ℕ) : ℝ := (2 + (1 - (q:ℝ))/(q:ℝ)^60) / 4

theorem score_polynomial {q : ℕ} {a z : ℂ} (hq : 0 < q)
    (ha : a^2=(q:ℂ)) (hz : ‖z‖=1) :
    (2 + ((twin ℂ q (2*59)).eval (a*(z+z⁻¹)) / (q:ℂ)^60).re) / 4 = score z := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have hnq : (q:ℂ)^60 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have he : ‖z^120‖=1 := by rw [norm_pow,hz,one_pow]
  rw [twin_unit ha hn (59), show 59+1=60 by rfl, show 2*59+2=120 by rfl,
    mul_div_cancel_left₀ _ hnq, inv_pow,Complex.inv_eq_conj he, Complex.add_re,
    Complex.conj_re,score]
  ring

theorem score_interval {z : ℂ} (hz : ‖z‖=1) :
    0 ≤ score z ∧ score z ≤ 1 := by
  have h := Complex.abs_re_le_norm (z^120)
  rw [norm_pow,hz,one_pow] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold score
  constructor <;> linarith

theorem score_full {z : ℂ} (hz : z^120=1) : score z=1 := by
  rw [score,hz,Complex.one_re]
  norm_num

theorem local_diagonal {V : Type*} {q : ℕ} (G : Tree.Geometry V q) (x : V) :
    (2 + root G x (twin ℝ q (2*59)) / (q:ℝ)^60) / 4 = localMean q := by
  rw [twin_root,localMean]

theorem local_interval {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ localMean q ∧ localMean q ≤ 1/2 := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : (0:ℝ) < (q:ℝ)^60 := by positivity
  have hlo : -1 ≤ (1 - (q:ℝ))/(q:ℝ)^60 := by
    rw [le_div_iff₀ hp]
    have h' : (q:ℝ) ≤ (q:ℝ)^60 := le_self_pow₀ h (by decide)
    linarith
  have hhi := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
  unfold localMean
  constructor <;> linarith

variable {ι κ : Type*} {A E : Finset ι} {B : Finset κ} {z : ι → κ → ℂ}
  {q : κ → ℕ} {δ : ℝ}

theorem mean_bound (hq : ∀ i ∈ B, 1 ≤ q i) :
    ∏ i ∈ B, localMean (q i) ≤ (1/2:ℝ)^B.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun i hi => (local_interval (hq i hi)).1)
    (fun i hi => (local_interval (hq i hi)).2)

theorem exceptional (hs : E ⊆ A) (hz : ∀ x ∈ A, ∀ i ∈ B, ‖z x i‖=1)
    (he : ∀ x ∈ E, ∀ i ∈ B, (z x i)^120=1)
    (hq : ∀ i ∈ B, 1 ≤ q i)
    (htrace : (∑ x ∈ A, ∏ i ∈ B, score (z x i)) ≤
      A.card * ((∏ i ∈ B, localMean (q i)) + δ)) :
    (E.card:ℝ) ≤ A.card * ((1/2:ℝ)^B.card + δ) := by
  have hsum : (∑ x ∈ E, ∏ i ∈ B, score (z x i)) = (E.card : ℝ) := by
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x hx =>
      prod_eq_one (fun i hi => score_full (he x hx i hi)))]
    simp
  rw [← hsum]
  refine le_trans ?_ (htrace.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mean_bound hq) _) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg hs fun x hx _ =>
    prod_nonneg fun i hi => (score_interval (hz x hx i hi)).1

end QV.Supply
