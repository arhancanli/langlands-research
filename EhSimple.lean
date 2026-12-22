import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Detecting classes after taking the quotient by the bad terms and
by the central equations. No assumption of global semisimplicity. -/
noncomputable section
namespace QV.Enhancement

section Simple
variable {R S : Type*} [Ring R] [AddCommGroup S] [Module R S] [IsSimpleModule R S]

theorem generate {x : S} (hx : x ≠ 0) (y : S) : ∃ a : R, a • x = y :=
  IsSimpleModule.toSpanSingleton_surjective R hx y

/-- An operator is zero on a simple quotient if every composite through
it between two nonzero spherical corners vanishes. -/
theorem bad_action (p b : R) (x : S) (hp : p • x ≠ 0)
    (h : ∀ r s : R, (p * r * b * s * p) • x = 0) (z : S) : b • z = 0 := by
  by_contra hz
  obtain ⟨s, hs⟩ := generate (R := R) hp z
  obtain ⟨r, hr⟩ := generate (R := R) hz x
  apply hp
  simpa only [mul_smul, hs, hr] using h r s

end Simple

section Survive
variable {K M S R ι κ : Type*} [Field K] [Ring R]
  [AddCommGroup M] [Module K M] [Module R M]
  [AddCommGroup S] [Module K S] [Module R S] [IsSimpleModule R S]

def relations (p : R) (b : ι → R) (c : κ → R) (M : Type*) [AddCommGroup M]
    [Module R M] : Set M :=
  {x | (∃ i r z, x = (p * r * b i) • z) ∨ ∃ j z, x = (c j) • z}

theorem survive (p : R) (b : ι → R) (c : κ → R)
    (f : M →ₗ[K] S) (hf : ∀ (r : R) (m : M), f (r • m) = r • f m)
    (x : M) (hx : p • f x ≠ 0)
    (hb : ∀ i r s, (p * r * b i * s * p) • f x = 0)
    (hc : ∀ j (v : S), c j • v = 0) :
    p • x ∉ Submodule.span K (relations p b c M) := by
  have h : Submodule.span K (relations p b c M) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    intro y hy
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hy with (⟨i, r, z, rfl⟩ | ⟨j, z, rfl⟩)
    · rw [hf, mul_smul, bad_action p (b i) (f x) hx (hb i), smul_zero]
    · rw [hf, hc]
  intro hn
  exact hx ((hf p x).symm.trans (LinearMap.mem_ker.mp (h hn)))

end Survive
end QV.Enhancement
