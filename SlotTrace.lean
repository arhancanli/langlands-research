import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace QV.Lifting

open LinearMap
open scoped Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The nilradical for a maximal parabolic, in an arbitrary basis. -/
def radicalBlock (W : Submodule k V) (X : Module.End k V) : Prop :=
  (∀ v, X v ∈ W) ∧ ∀ w ∈ W, X w = 0

theorem radical_square (W : Submodule k V) {X Y : Module.End k V}
    (h : radicalBlock W X) (g : radicalBlock W Y) : X * Y = 0 := by
  ext v
  exact h.2 _ (g.1 v)

variable [FiniteDimensional k V]

theorem trace_test (A : Module.End k V) (f : V →ₗ[k] k) (v : V) :
    trace k V (A * f.smulRight v) = f (A v) := by
  have h : A * f.smulRight v = f.smulRight (A v) := by
    ext x
    simp
  rw [h, trace_smulRight]

/-- If a subspace is not stable, the trace pairing takes every value
on its radical. This works also when the rank is zero in the field. -/
theorem radical_full (A : Module.End k V) (W : Submodule k V)
    (h : ∃ w ∈ W, A w ∉ W) (c : k) :
    ∃ X : Module.End k V, radicalBlock W X ∧ trace k V (A * X) = c := by
  obtain ⟨w,hw,ha⟩ := h
  have hq : W.mkQ (A w) ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact ha
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hq
  refine ⟨(f.comp W.mkQ).smulRight (c • w), ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact W.smul_mem _ (W.smul_mem _ hw)
  · intro x hx
    have h0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
    simp [h0]
  · rw [trace_test]
    simp only [map_smul, comp_apply, hf, smul_eq_mul, mul_one]

theorem character_detects {B : Type*} (ψ : k → B) (b : B)
    (hn : ∃ c, ψ c ≠ b) (A : Module.End k V) (W : Submodule k V)
    (h : ∃ w ∈ W, A w ∉ W) :
    ∃ X : Module.End k V, radicalBlock W X ∧ ψ (trace k V (A * X)) ≠ b := by
  obtain ⟨c,hc⟩ := hn
  obtain ⟨X,hX,e⟩ := radical_full A W h c
  exact ⟨X,hX,by rw [e]; exact hc⟩

end QV.Lifting
