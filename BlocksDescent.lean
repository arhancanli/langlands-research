import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Two linear consequences of the geometric inputs.
The functions in the first lemma only require finite support in degree. -/
namespace QV.Blocks
open LinearMap

variable {k E F X : Type*} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F]

theorem no_shift_eigenvector
    (deg : X → ℤ) (step : X → X) (hstep : ∀ x, deg x < deg (step x))
    (f : X → k) (s : Finset ℤ) (hs : ∀ x, f x ≠ 0 → deg x ∈ s)
    (c : k) (he : ∀ x, f x = c * f (step x)) : f = 0 := by
  classical
  let t := s.filter (fun d => ∃ x, deg x = d ∧ f x ≠ 0)
  funext x
  by_contra hx
  change f x ≠ 0 at hx
  have ht : t.Nonempty := ⟨deg x,Finset.mem_filter.mpr ⟨hs x hx,x,rfl,hx⟩⟩
  obtain ⟨i,hi,hmax⟩ := t.exists_max_image id ht
  obtain ⟨y,hy,hn⟩ := (Finset.mem_filter.mp hi).2
  have hn' : f (step y) ≠ 0 := by
    intro h
    exact hn (by rw [he y,h,mul_zero])
  have le : deg (step y) ≤ i :=
    hmax _ (Finset.mem_filter.mpr ⟨hs _ hn',step y,rfl,hn'⟩)
  exact (hstep y).not_ge (le.trans hy.ge)

theorem shift_minus_scalar_injective
    (ev : E →ₗ[k] (X → k)) (hinj : Function.Injective ev) (T : E →ₗ[k] E)
    (deg : X → ℤ) (step : X → X) (hstep : ∀ x, deg x < deg (step x))
    (hs : ∀ v, ∃ s : Finset ℤ, ∀ x, ev v x ≠ 0 → deg x ∈ s)
    (ht : ∀ v x, ev (T v) (step x) = ev v x)
    (c : k) : Function.Injective (T - c • (LinearMap.id : E →ₗ[k] E)) := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr (fun v hv => ?_)
  change v = 0
  have h : T v = c • v := sub_eq_zero.mp hv
  obtain ⟨s,hv⟩ := hs v
  apply hinj
  rw [map_zero]
  exact no_shift_eigenvector deg step hstep _ s hv c (fun x => by
    rw [← ht v x, h, map_smul]; rfl)

theorem no_generalized_vector (f : E →ₗ[k] E) (hf : Function.Injective f)
    (n : ℕ) (v : E) (h : f^[n] v = 0) : v = 0 := by
  apply hf.iterate n
  exact h.trans (Function.iterate_fixed (map_zero f) n).symm

theorem trace_injective (inc : E →ₗ[k] F) (tr : F →ₗ[k] E) (d : k)
    (hd : d ≠ 0) (h : ∀ x, tr (inc x) = d • x) : Function.Injective inc := by
  intro x y he
  have h' : d • (x-y) = 0 := by rw [smul_sub, ← h, ← h, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hd)

theorem trace_one [FiniteDimensional k E] [FiniteDimensional k F]
    (inc : E →ₗ[k] F) (tr : F →ₗ[k] E) (d : k)
    (hd : d ≠ 0) (h : ∀ x, tr (inc x) = d • x)
    (lo : Module.finrank k E = 1) (hi : Module.finrank k F ≤ 1) :
    Module.finrank k F = 1 :=
  Nat.le_antisymm hi (lo ▸ LinearMap.finrank_le_finrank_of_injective
    (trace_injective inc tr d hd h))

end QV.Blocks
