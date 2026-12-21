import ProbePower
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! Error after the double filter at an arbitrary integer displacement.
A is the additive coefficient extended by zero to nonpositive indices. -/
noncomputable section
open Filter Topology
namespace QV.Probe

variable {q : ℝ}

def mass (q : ℝ) (i : ℕ) : ℝ := (1+i:ℝ)*|square q i| *(q⁻¹^2)^i

theorem mass_pos (q : ℝ) (i : ℕ) : 0 ≤ mass q i := by unfold mass; positivity

theorem finite_mass (hq : 0 < q) (h1 : q < 1) : Summable (mass q) := by
  refine Summable.of_nonneg_of_le (mass_pos q) (fun i => ?_)
    ((square_summable hq h1 (2*(q⁻¹^2))).mul_left 2)
  rw [mass, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_pow]
  have hl := add_le_add (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)) (linear_bound i)
  have hi := mul_le_mul_of_nonneg_right hl
     (show (0:ℝ) ≤ |square q i| *(q⁻¹^2)^i by positivity)
  linarith

def weight (q : ℝ) (n : ℤ) := (1+|(n:ℝ)|)*q^(2*n)

theorem weight_pos (hq : 0 < q) (n : ℤ) : 0 < weight q n := by unfold weight; positivity

theorem translate_weight (hq : 0 < q) (n : ℤ) (i : ℕ) :
    |square q i| * weight q (n-i) ≤ weight q n * mass q i := by
  have ht : 1+|(n:ℝ)-(i:ℝ)| ≤ (1+|(n:ℝ)|)*(1+i:ℝ) := by
    have h := abs_sub (n:ℝ) i
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)] at h
    nlinarith [mul_nonneg (abs_nonneg (n:ℝ)) (Nat.cast_nonneg (α:=ℝ) i)]
  have hpow : q ^ (2 * (n - (i:ℤ))) = q ^ (2*n) * (q⁻¹^2)^i := by
    rw [mul_sub, zpow_sub₀ hq.ne', div_eq_mul_inv, ← inv_zpow,
        zpow_mul q⁻¹, zpow_natCast, zpow_ofNat]
  unfold weight mass
  rw [Int.cast_sub, Int.cast_natCast, hpow]
  have hm := mul_le_mul_of_nonneg_right ht
     (show (0:ℝ) ≤ |square q i| *q^(2*n)*(q⁻¹^2)^i by positivity)
  linarith

theorem affine_complex (hq : 0 < q) (h1 : q < 1) (n : ℤ) (H : ℂ) :
    HasSum (fun i : ℕ => (square q i : ℂ)*(((n-(i:ℤ):ℤ):ℂ)+H)) 0 := by
  have hs : Summable (square q) := by simpa using (square_summable hq h1 1).of_norm
  have hz := hs.hasSum
  rw [square_zero hq h1] at hz
  have ha := ((Complex.ofRealCLM.hasSum hz).mul_right ((n:ℂ)+H)).sub
    (Complex.ofRealCLM.hasSum (square_linear hq h1))
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, zero_mul, sub_zero] at ha
  refine ha.congr_fun fun i => ?_
  push_cast
  ring

def correction (A C : ℤ → ℂ) (H : ℂ) (m : ℤ) := A m-C m-((m:ℂ)+H)

theorem filter_bound (hq : 0 < q) (h1 : q < 1) (n : ℤ) (A C : ℤ → ℂ)
    (H : ℂ) {B : ℝ} (he : ∀ m, ‖correction A C H m‖ ≤ B*weight q m) :
    Summable (fun i : ℕ => (square q i : ℂ)*(A (n-i)-C (n-i))) ∧
    ‖∑' i : ℕ, (square q i : ℂ)*(A (n-i)-C (n-i))‖ ≤
      B * weight q n * ∑' i, mass q i := by
  let g (i : ℕ) := (square q i : ℂ)*correction A C H (n-i)
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left
     ((norm_nonneg _).trans (he n)) (weight_pos hq n)
  have h : ∀ i : ℕ, ‖g i‖ ≤ B*weight q n*mass q i := by
    intro i
    rw [show g i = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (translate_weight hq n i) hb]
  have hs := (finite_mass hq h1).mul_left (B * weight q n)
  have hg := Summable.of_norm_bounded hs h
  have htotal : HasSum (fun i : ℕ => (square q i : ℂ)*(A (n-i)-C (n-i))) (∑' i, g i) := by
    have ha := hg.hasSum.add (affine_complex hq h1 n H)
    rw [add_zero] at ha
    refine ha.congr_fun fun i => ?_
    unfold g correction
    ring
  refine ⟨htotal.summable,?_⟩
  rw [htotal.tsum_eq, ← tsum_mul_left]
  have hgn := Summable.of_nonneg_of_le (fun i => norm_nonneg (g i)) h hs
  exact (norm_tsum_le_tsum_norm hgn).trans (hgn.tsum_le_tsum h hs)

end QV.Probe
