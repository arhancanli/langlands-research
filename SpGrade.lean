import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Local weight gradings on a faithful representation. Each pure
summand may use a different spanning set at every place. -/
namespace QV.Spectrum
noncomputable section
variable {K V ι P : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem recover_degree {u b : ℝ} (hu : 1 < u) (hb : 0 ≤ b)
    {d : ℕ} (hd : d ≠ 0) {j : ℤ} (h : (u ^ j) ^ d = b ^ d) :
    u ^ j = b := by
  exact (pow_left_inj₀ (zpow_nonneg (zero_le_one.trans hu.le) _) hb hd).mp h

theorem unique_grade {u b : ℝ} (hu : 1 < u) {i j : ℤ}
    (hi : u ^ i = b) (hj : u ^ j = b) : i = j :=
  (zpow_right_strictMono₀ hu).injective (hi.trans hj.symm)

theorem on_span {U : Submodule K V} {B : Set V} (hB : Submodule.span K B = U)
    {T : V →ₗ[K] V} {a : K} (h : ∀ x ∈ B, T x = a • x) (x : V) (hx : x ∈ U) :
    T x = a • x := by
  let S := T - a • (LinearMap.id : V →ₗ[K] V)
  have hU : U ≤ LinearMap.ker S := by
    rw [← hB, Submodule.span_le]
    intro z hz
    simpa [S, sub_eq_zero] using h z hz
  simpa [S, sub_eq_zero] using hU hx

theorem ext_on_pieces (U : ι → Submodule K V) (hU : (⨆ i, U i) = ⊤)
    {T S : V →ₗ[K] V} (h : ∀ i, ∀ x ∈ U i, T x = S x) : T = S := by
  have ht : (⊤ : Submodule K V) ≤ LinearMap.ker (T - S) := by
    rw [← hU]
    refine iSup_le fun i x hx => ?_
    simpa [sub_eq_zero] using h i x hx
  ext x
  simpa [sub_eq_zero] using ht (Submodule.mem_top (x := x))

structure Grading (P ι K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  U : ι → Submodule K V
  span : (⨆ i, U i) = ⊤
  basis : P → ι → Set V
  spanning : ∀ p i, Submodule.span K (basis p i) = U i
  d : P → ℕ
  positive : ∀ p, d p ≠ 0
  u : ℝ
  q : 1 < u
  b : ι → ℝ
  hb : ∀ i, 0 ≤ b i
  m : P → Kˣ → V →ₗ[K] V
  localWeight : ∀ p i, ∀ x ∈ basis p i,
    ∃ j : ℤ, (u ^ j) ^ d p = (b i) ^ d p ∧ ∀ t : Kˣ, m p t x = (t : K) ^ j • x

variable (G : Grading P ι K V)

theorem Grading.scalar (i : ι) (t : Kˣ) :
    ∃ a : K, ∀ p, ∀ x ∈ G.U i, G.m p t x = a • x := by
  by_cases h : ∃ j : ℤ, G.u ^ j = G.b i
  · obtain ⟨j, hj⟩ := h
    refine ⟨(t : K)^j, fun p => on_span (G.spanning p i) ?_⟩
    intro z hz
    obtain ⟨k, hk, eval⟩ := G.localWeight p i z hz
    have eq := unique_grade G.q (recover_degree G.q (G.hb i) (G.positive p) hk) hj
    exact eq ▸ eval t
  · refine ⟨0, fun p => on_span (G.spanning p i) ?_⟩
    intro z hz
    obtain ⟨k, hk, _⟩ := G.localWeight p i z hz
    exact (h ⟨k, recover_degree G.q (G.hb i) (G.positive p) hk⟩).elim

theorem Grading.independent (p r : P) : G.m p = G.m r := by
  funext t
  apply ext_on_pieces G.U G.span
  intro i x hx
  obtain ⟨_, ha⟩ := G.scalar i t
  exact (ha p x hx).trans (ha r x hx).symm

theorem Grading.centralizes (p : P) (t : Kˣ) (S : V →ₗ[K] V)
    (h : ∀ i, ∀ x ∈ G.U i, S x ∈ G.U i) :
    (G.m p t).comp S = S.comp (G.m p t) := by
  apply ext_on_pieces G.U G.span
  intro i x hx
  obtain ⟨_, ha⟩ := G.scalar i t
  simp only [LinearMap.comp_apply, ha p x hx, ha p _ (h i x hx), map_smul]

end
end QV.Spectrum
