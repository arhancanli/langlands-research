import Separation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! An alternative to repeated chain-rule estimates. A disk of radius c/r
    in the complexified ray coordinate gains one power of r per derivative. -/
noncomputable section
open Filter Asymptotics Metric Set
open scoped Topology
namespace QV.Angular

theorem restrict_derivatives {g : ℂ → ℂ} {x : ℝ} (hg : AnalyticAt ℂ g (x : ℂ))
    (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => g y) x = iteratedDeriv n g (x : ℂ) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    suffices h : deriv (fun y : ℝ => g y) =ᶠ[𝓝 x] (fun y : ℝ => deriv g y) by
      exact (h.iteratedDeriv_eq n).trans (ih hg.deriv)
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hg.eventually_analyticAt]
      with y hy
    exact hy.differentiableAt.hasDerivAt.comp_ofReal.deriv

def Disc (f : ℝ → ℂ) (x R C : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball (x : ℂ) R) ∧
    (∀ z ∈ sphere (x : ℂ) R, ‖g z‖ ≤ C) ∧
    f =ᶠ[𝓝 x] (fun y : ℝ => g y)

theorem Disc.derivatives {f : ℝ → ℂ} {x R C : ℝ} (hR : 0 < R) (hf : Disc f x R C)
    (n : ℕ) :
    ContDiffAt ℝ n f x ∧ ‖iteratedDeriv n f x‖ ≤ n.factorial * C / R^n := by
  obtain ⟨g, hg, hb, he⟩ := hf
  have ha := hg.differentiableOn.analyticAt (ball_mem_nhds _ hR)
  constructor
  · have hr : ContDiffAt ℝ n g (x : ℂ) := ha.contDiffAt.restrict_scalars ℝ
    exact (hr.comp x (Complex.ofRealCLM.contDiff.contDiffAt)).congr_of_eventuallyEq he
  · rw [he.iteratedDeriv_eq n, restrict_derivatives ha]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hg hb

def DiscBound (f : ℝ → ℝ → ℂ) (L B : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ y ∈ Icc 0 L, Disc (f r) y (c/r) (C * r^(-B))

theorem DiscBound.control {f : ℝ → ℝ → ℂ} {L B : ℝ} (hL : 0 < L)
    (hf : DiscBound f L B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ContDiffOn ℝ n (f r) (Icc 0 L) ∧
      ∀ y ∈ Icc 0 L, ‖iteratedDerivWithin n (f r) (Icc 0 L) y‖
        ≤ C * r ^ ((n : ℝ) - B) := by
  obtain ⟨c, C, hc, hC, h⟩ := hf
  refine ⟨n.factorial * C / c^n, by positivity, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr'
  have h0 : 0 < r := hr'
  have hall := fun y hy => (hr y hy).derivatives (div_pos hc h0) n
  refine ⟨fun y hy => (hall y hy).1.contDiffWithinAt, fun y hy => ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) (hall y hy).1 hy]
  refine (hall y hy).2.trans_eq ?_
  rw [div_pow, div_div_eq_mul_div, sub_eq_add_neg, Real.rpow_add h0, Real.rpow_natCast]
  ring

theorem bound_of_discs {q b B : ℝ} (hq : 0 < q) {x : ℝ → ℝ} {f : ℝ → ℝ → ℂ}
    (hd : ∀ L : ℝ, 0 < L → DiscBound (moved q b x f) L B) :
    RayBound q b x f := by
  refine ⟨B, fun n => ?_⟩
  have hl : 0 < width q n := by unfold width; positivity
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    (hd _ hl).control hl (n+1)

end QV.Angular
