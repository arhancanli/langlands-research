import TwistPlane

noncomputable section
namespace QV.Twists

open Finset Filter
open scoped ComplexConjugate Topology

variable {ι α : Type*}

def avg (s : Finset ι) (w f : ι → ℝ) := ∑ i ∈ s, w i * f i
def energy (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ) := avg s w (fun i => ‖f i‖^2)

def phaseTerm (z : ℂ) (r a : ι → ℂ) (i : ι) :=
  (conj (a i) * ((1-z)*r i)^2).re

theorem energy_bound (z : ℂ) (s : Finset ι) (w : ι → ℝ) (r t a : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ‖z‖=1)
    (ha : ∀ i, ‖a i‖=1) (ht : ∀ i, a i*conj (t i)=t i) :
    (1-dist z/2)*energy s w r + (dist z-1)*energy s w t -
       avg s w (phaseTerm z r a)/2 ≤ energy s w (fun i => packet z (r i) (t i)) := by
  unfold energy avg phaseTerm
  rw [mul_sum,mul_sum,← sum_add_distrib,div_eq_mul_inv (∑ i ∈ s, _), sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  convert mul_le_mul_of_nonneg_left
    (packet_bound z (r i) (t i) (a i) hz (ha i) (ht i)) (hw i hi) using 1
  ring

theorem packet_floor (z : ℂ) (s : α → Finset ι) (w : α → ι → ℝ) (r t a : ι → ℂ)
    (hw : ∀ b, ∀ i ∈ s b, 0 ≤ w b i) (hz : ‖z‖=1) (hx : z.re ≤ -(1/2))
    (ha : ∀ i, ‖a i‖=1) (ht : ∀ i, a i*conj (t i)=t i)
    {l : Filter α} {m : ℝ} (hm : 9/10 ≤ m)
    (hr : Tendsto (fun b => energy (s b) (w b) r) l (𝓝 m))
    (htr : Tendsto (fun b => energy (s b) (w b) t) l (𝓝 m))
    (he : Tendsto (fun b => avg (s b) (w b) (phaseTerm z r a)) l (𝓝 0)) :
    ∀ᶠ b in l, 4/3 < energy (s b) (w b) (fun i => packet z (r i) (t i)) := by
  have h := ((hr.const_mul (1-dist z/2)).add (htr.const_mul (dist z-1))).sub
    (he.div_const 2)
  have hlim : 4/3 < (1-dist z/2)*m+(dist z-1)*m-0/2 := by
    have hh := dist_lower z hz hx
    have hp := mul_le_mul hh hm (by norm_num) (by linarith)
    linarith
  filter_upwards [h.eventually (lt_mem_nhds hlim)] with b hb
  exact lt_of_lt_of_le hb (energy_bound z (s b) (w b) r t a (hw b) hz ha ht)

end QV.Twists
