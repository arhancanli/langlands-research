import MixedLimit

noncomputable section
namespace QV.Mixed

open Finset Filter
open scoped Topology ComplexConjugate

theorem expansion (a r : ℂ) :
    ‖a+r‖^2=‖a‖^2+‖r‖^2+2*(r*conj a).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable {ι : Type*}

theorem trace_bound (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2)
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

def mass (s : Finset ι) (w : ι → ℝ) (a : ι → ℂ) := ∑ i ∈ s, w i * ‖a i‖^2

def pairing (s : Finset ι) (w : ι → ℝ) (r a : ι → ℂ) :=
  ∑ i ∈ s, (w i : ℂ) * (r i * conj (a i))

theorem trace_sum (s : Finset ι) (w : ι → ℝ) (r a : ι → ℂ) :
    mass s w (a+r) = mass s w a + mass s w r + 2*(pairing s w r a).re := by
  unfold mass pairing
  rw [Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, expansion,Complex.re_ofReal_mul]
  ring

theorem trace_limit {α : Type*} {l : Filter α} (s : α → Finset ι)
    (w : α → ι → ℝ) (r a : ι → ℂ)
    (hr : Tendsto (fun n => mass (s n) (w n) (a+r)) l (𝓝 1))
    (ha : Tendsto (fun n => mass (s n) (w n) a) l (𝓝 1))
    (hm : Tendsto (fun n => pairing (s n) (w n) r a) l (𝓝 0)) :
    Tendsto (fun n => mass (s n) (w n) r) l (𝓝 0) := by
  have h := (hr.sub ha).sub ((Complex.continuous_re.tendsto _ |>.comp hm).const_mul 2)
  simp only [Function.comp_def,Complex.zero_re,sub_self,mul_zero,trace_sum] at h
  convert h using 1
  ext n
  ring

theorem witness_exclusion {α : Type*} {l : Filter α} [l.NeBot]
    (f g : α → ℝ) (c : ℝ)
    (h : ∀ᶠ n in l, g n ≤ c*f n)
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 1)) : False := by
  have h1 := le_of_tendsto_of_tendsto hg (hf.const_mul c) h
  norm_num at h1

end QV.Mixed
