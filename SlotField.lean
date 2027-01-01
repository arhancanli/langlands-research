import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace QV.Lifting

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem orbit_mem (a : Kˣ) (W : Submodule k K)
    (h : ∀ x ∈ W, (a : K) * x ∈ W) {x : K} (hx : x ∈ W) (i : ℕ) :
    (a : K) ^ i * x ∈ W := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact h _ ih

theorem stable_full (a : Kˣ) (gen : ∀ b : Kˣ, b ∈ Submonoid.powers a)
    (W : Submodule k K) (hw : W ≠ ⊥)
    (h : ∀ x ∈ W, (a : K) * x ∈ W) : W = ⊤ := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  apply top_unique
  intro y _
  by_cases hy : y = 0
  · rw [hy]
    exact W.zero_mem
  obtain ⟨i,hi⟩ := gen (Units.mk0 (y/x) (div_ne_zero hy h0))
  have eq : (a : K)^i = y/x := by
    change a ^ i = _ at hi
    norm_cast
    rw [hi, Units.val_mk0]
  simpa [eq, div_mul_cancel₀ _ h0] using orbit_mem a W h hx i

theorem elliptic_exists (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Finite K] :
    ∃ A : Module.End k K, ∀ W : Submodule k K, W ≠ ⊥ → W ≠ ⊤ →
      ∃ w ∈ W, A w ∉ W := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  refine ⟨LinearMap.mulLeft k (a : K), ?_⟩
  intro W hw ht
  by_contra! h
  exact ht (stable_full a ha W hw h)

end QV.Lifting
