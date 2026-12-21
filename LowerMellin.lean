import Lower

/-! The alternative analytic criterion from the lower unipotent differences.
    Here the clearing factor may be any entire function. -/
noncomputable section
open Filter Set Asymptotics
open scoped Topology
namespace QV.Angular

def localPolynomial (q : ℝ) (a b s : ℂ) : ℂ :=
  (1-a * (q:ℂ)^(s-1)) * (1-b * (q:ℂ)^(s-1))

theorem localPolynomial_entire {q : ℝ} (hq : 1 < q) (a b : ℂ) :
    Differentiable ℂ (localPolynomial q a b) := by
  have hn : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hu : Differentiable ℂ (fun s : ℂ => (q:ℂ) ^ (s-1)) :=
    (differentiable_id.sub (differentiable_const _)).const_cpow (.inl hn)
  exact ((differentiable_const _).sub ((differentiable_const _).mul hu)).mul
    ((differentiable_const _).sub ((differentiable_const _).mul hu))

theorem localPolynomial_zero {q : ℝ} (hq : 1 < q) {a b s : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (h : localPolynomial q a b s = 0) : s.re = 1 := by
  have hp := zero_lt_one.trans hq
  have aux : ∀ u : ℂ, ‖u‖ = 1 → 1-u*(q:ℂ)^(s-1) = 0 → s.re = 1 := by
    intro u hu hz
    have hn := congrArg norm (sub_eq_zero.mp hz).symm
    rw [norm_mul, hu, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, norm_one,
      ← Real.rpow_zero q, Real.rpow_right_inj hp hq.ne', Complex.sub_re,
      Complex.one_re, sub_eq_zero] at hn
    exact hn
  rcases mul_eq_zero.mp h with e|e
  · exact aux a ha e
  · exact aux b hb e

/-- One expansion over finitely many ray representatives. The weights
    may absorb nonvanishing exponentials and fixed factorials. -/
structure LowerSum where
  n : ℕ
  m : ℕ
  j : ℕ
  hj : j ≤ m
  lattice : Fin n → LatticeShift
  data : ∀ i, LowerData (lattice i)
  w : Fin n → ℂ → ℂ
  hw : ∀ i, Differentiable ℂ (w i)
  cont : ∀ i, ContinuousOn (weight m ((data i).a m j)) (Ioi 0)
  top : ∀ i (A : ℝ), weight m ((data i).a m j) =O[atTop] (fun r => r^(-A))

namespace LowerSum
variable (X : LowerSum)

theorem rapid (i : Fin X.n) : Rapid (weight X.m ((X.data i).a X.m X.j)) :=
  ⟨(X.cont i).locallyIntegrableOn measurableSet_Ioi, X.top i,
    fun b => (((X.data i).flat X.hj).power (X.m+1)) (-b)⟩

theorem converges (i : Fin X.n) (s : ℂ) :
    MellinConvergent (weight X.m ((X.data i).a X.m X.j)) s :=
  mellinConvergent_of_isBigO_rpow (X.rapid i).localInt ((X.rapid i).top (s.re+1))
    (by linarith) ((X.rapid i).bottom (s.re-1)) (by linarith)

def value (s : ℂ) :=
  ∑ i, X.w i s * mellin (weight X.m ((X.data i).a X.m X.j)) (shift s)

theorem entire : Differentiable ℂ X.value := by
  unfold value
  exact Differentiable.fun_sum fun i _ => (X.hw i).mul (X.rapid i).entire

end LowerSum

/-- Start on two discs of convergence. The joint denominator can be
    cleared if the two local correction factors have disjoint zero sets
    after reflection. The two possible uses are finite Euler factors or
    archimedean polynomials after an auxiliary highly ramified twist. -/
theorem lower_criterion (X Y : LowerSum) {a b ε P Q : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hbn : ∃ z, b z ≠ 0)
    (he : Differentiable ℂ ε) (hp : Differentiable ℂ P) (hq : Differentiable ℂ Q)
    (hdis : ∀ s, P s = 0 → Q (1-s) ≠ 0) {r l : ℂ}
    (hr : ∀ᶠ s in 𝓝 r, X.value s * b s = P s * a s)
    (hl : ∀ᶠ s in 𝓝 l, ε s * Y.value (1-s) * b s = Q (1-s) * a s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, g s * b s = a s := by
  have hd : Differentiable ℂ (fun s : ℂ => 1-s) :=
    (differentiable_const _).sub differentiable_id
  have h₁ := hq.comp hd
  have h₂ := he.mul (Y.entire.comp hd)
  apply glue hp h₁ X.entire h₂ hb hbn _ _ hdis
  · exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (X.entire.mul hb)).eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hp.mul ha)) hr)
  · exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (h₂.mul hb)).eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (h₁.mul ha)) hl)

theorem lower_artin (X Y : LowerSum) {a b ε : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hbn : ∃ z, b z ≠ 0)
    (he : Differentiable ℂ ε) {q : ℝ} (hq : 1 < q)
    {α β γ δ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hδ : ‖δ‖ = 1)
    {r l : ℂ}
    (hr : ∀ᶠ s in 𝓝 r, X.value s * b s = localPolynomial q α β s * a s)
    (hl : ∀ᶠ s in 𝓝 l, ε s * Y.value (1-s) * b s =
      localPolynomial q γ δ (1-s) * a s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s, g s * b s = a s := by
  apply lower_criterion X Y ha hb hbn he (localPolynomial_entire hq α β)
    (localPolynomial_entire hq γ δ) _ hr hl
  intro s hp hp'
  have h := localPolynomial_zero hq hα hβ hp
  have h' := localPolynomial_zero hq hγ hδ hp'
  rw [Complex.sub_re, Complex.one_re] at h'
  linarith

end QV.Angular
