import Dilation

/-! A holomorphic continuation criterion for a finite sum of angular Mellin transforms.
    The two representations of the quotient are only needed on open discs of
    absolute convergence. They may be disjoint. The reflection uses 1-s. -/

noncomputable section
open Filter
open scoped Topology
namespace QV.Angular

private theorem identity {u v : ℂ → ℂ} {z : ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (h : u =ᶠ[𝓝 z] v) : u = v :=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr hu).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hv) h

theorem glue {a b c d u v : ℂ → ℂ} (hc : Differentiable ℂ c)
    (hd : Differentiable ℂ d) (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (hb : Differentiable ℂ b) (hbn : ∃ z, b z ≠ 0)
    (hu' : ∀ z, u z * b z = c z * a z) (hv' : ∀ z, v z * b z = d z * a z)
    (hn : ∀ z, c z = 0 → d z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, g z * b z = a z := by
  classical
  have cross : (fun z => u z * d z) = (fun z => v z * c z) := by
    obtain ⟨z, hz⟩ := hbn
    apply identity (z := z) (hu.mul hd) (hv.mul hc)
    filter_upwards [(hb z).continuousAt.eventually_ne hz] with s hs
    apply mul_right_cancel₀ hs
    dsimp
    rw [mul_right_comm, hu', mul_right_comm (v s), hv']
    ring
  let g : ℂ → ℂ := fun z => if c z = 0 then v z / d z else u z / c z
  have gu : ∀ z, c z ≠ 0 → g z = u z / c z :=
    fun z hz => ite_eq_right hz
  have gv : ∀ z, d z ≠ 0 → g z = v z / d z := by
    intro z hz
    by_cases h : c z = 0
    · exact ite_eq_left h
    · rw [gu z h]
      exact (div_eq_div_iff h hz).mpr (congrFun cross z)
  refine ⟨g, ?_, ?_⟩
  · intro z
    by_cases h : c z = 0
    · have hd' := hn z h
      apply ((hv z).div (hd z) hd').congr_of_eventuallyEq
      filter_upwards [(hd z).continuousAt.eventually_ne hd'] with s hs using gv s hs
    · apply ((hu z).div (hc z) h).congr_of_eventuallyEq
      filter_upwards [(hc z).continuousAt.eventually_ne h] with s hs using gu s hs
  · intro z
    by_cases h : c z = 0
    · rw [gv z (hn z h), div_mul_eq_mul_div, hv', mul_div_cancel_left₀ _ (hn z h)]
    · rw [gu z h, div_mul_eq_mul_div, hu', mul_div_cancel_left₀ _ h]

/-- The number of ray classes can differ on the two sides of a functional equation. -/
structure Moments where
  n : ℕ
  prime : PrimeData
  f : Fin n → ℝ → ℂ
  w : Fin n → ℂ → ℂ
  hw : ∀ i, Differentiable ℂ (w i)
  rapid : ∀ i, Rapid (prime.defect (f i))

namespace Moments

def converges (m : Moments) (s : ℂ) : Prop :=
  ∀ i, MellinConvergent (m.f i) (shift s)

def value (m : Moments) (s : ℂ) : ℂ :=
  ∑ i, m.w i s * mellin (m.f i) (shift s)

def numerator (m : Moments) (s : ℂ) : ℂ :=
  ∑ i, m.w i s * mellin (m.prime.defect (m.f i)) (shift s)

theorem diff_num (m : Moments) : Differentiable ℂ m.numerator := by
  unfold numerator
  exact Differentiable.fun_sum fun i _ => (m.hw i).mul (m.rapid i).entire

theorem spec (m : Moments) {s : ℂ} (hs : m.converges s) :
    m.numerator s = m.prime.symbol s * m.value s := by
  unfold numerator value
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [m.prime.transform (hs i), mul_left_comm]

/-- If the primal and reflected expansions describe the same quotient in their
    respective starting domains, its apparent poles are all removable.
    Use a common entire denominator for the two Brauer expressions. -/
theorem remove_poles (m n : Moments) {a b ε : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hbn : ∃ z, b z ≠ 0)
    (he : Differentiable ℂ ε) {r l : ℂ}
    (hr : ∀ᶠ s in 𝓝 r, m.converges s ∧ m.value s * b s = a s)
    (hl : ∀ᶠ s in 𝓝 l, n.converges (1 - s) ∧
       ε s * n.value (1 - s) * b s = a s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, g s * b s = a s := by
  have hd : Differentiable ℂ (fun s : ℂ => 1 - s) :=
    (differentiable_const _).sub differentiable_id
  have hq := n.prime.diff_symbol.comp hd
  have hε := he.mul (n.diff_num.comp hd)
  apply glue m.prime.diff_symbol hq m.diff_num hε hb hbn
  · suffices h : (fun s => m.numerator s * b s) =
        (fun s => m.prime.symbol s * a s) from congrFun h
    apply identity (z := r) (m.diff_num.mul hb) (m.prime.diff_symbol.mul ha)
    filter_upwards [hr] with s hs
    simp only [Pi.mul_apply]
    rw [m.spec hs.1, mul_assoc, hs.2]
  · suffices h : (fun s => ε s * n.numerator (1 - s) * b s) =
        (fun s => n.prime.symbol (1 - s) * a s) from congrFun h
    apply identity (z := l) (hε.mul hb) (hq.mul ha)
    filter_upwards [hl] with s hs
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [n.spec hs.1, ← hs.2]
    ring
  · intro s hs hs'
    have h := m.prime.zero_line hs
    have h' := n.prime.zero_line hs'
    rw [Complex.sub_re, Complex.one_re] at h'
    linarith

end Moments
end QV.Angular
