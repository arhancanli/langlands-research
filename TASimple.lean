import TAFiber
import Mathlib.LinearAlgebra.Isomorphisms

/-! A single special fibre, without a multiplicity factor or a
semisimplicity assumption on the specialization. -/
noncomputable section
open LinearMap Finset
namespace QV.TypeA

variable {B Q V : Type*} [Ring B] [AddCommGroup Q] [Module B Q]
    [AddCommGroup V] [Module B V]

theorem remove_coordinates {ι : Type*} (s : Finset ι) (f : ι → Q)
    {v : V} (hv : v ≠ 0)
    (hs : ∀ a : B, (∀ i ∈ s, a • f i = 0) → a • v = 0) :
    ∃ (x : Q) (w : V), w ≠ 0 ∧ ∀ a : B, a • x = 0 → a • w = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (hv (by simpa using hs 1 (by simp))).elim
  | @insert i s _ ih =>
    by_cases h : ∀ a : B, (∀ j ∈ s, a • f j = 0) → a • v = 0
    · exact ih h
    obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨hz,hv'⟩ := not_imp.mp ha
    refine ⟨a • f i,a • v,hv',fun b hb => ?_⟩
    rw [← mul_smul]
    apply hs
    intro j hj
    rw [mul_smul]
    rcases mem_insert.mp hj with he|hj
    · subst j
      exact hb
    rw [hz j hj,smul_zero]

theorem cyclic_subquotient [IsSimpleModule B V]
    {x : Q} {v : V} (hv : v ≠ 0)
    (h : ∀ a : B, a • x = 0 → a • v = 0) :
    ∃ S : Submodule B Q, ∃ g : S →ₗ[B] V, Function.Surjective g := by
  let f := toSpanSingleton B Q x
  let k := toSpanSingleton B V v
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  have hk : ker f.rangeRestrict ≤ ker k := by
    rw [ker_rangeRestrict]
    exact fun a ha => mem_ker.mpr (h a (mem_ker.mp ha))
  refine ⟨range f, f.rangeRestrict.liftOfSurjective hf ⟨k,hk⟩, ?_⟩
  intro w
  obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective B hv w
  exact ⟨f.rangeRestrict a, (LinearMap.equivOfSurjective_apply hf hk).trans ha⟩

variable {R M : Type*} [CommRing R] [Algebra R B] [AddCommGroup M]
    [Module R M] [Module.Finite R M]
    {ρ : B →ₐ[R] Module.End R M} {m : Ideal R}

theorem specialization_subquotient [IsSimpleModule B V]
    (hρ : Function.Injective ρ)
    (hm : ∀ a ∈ m, ∀ w : V, algebraMap R B a • w = 0)
    (q : M → Q) (hq : ∀ b x, q (ρ b x) = b • q x)
    (hz : ∀ x, q x = 0 → x ∈ m • (⊤ : Submodule R M)) :
    ∃ S : Submodule B Q, ∃ g : S →ₗ[B] V, Function.Surjective g := by
  classical
  have := IsSimpleModule.nontrivial B V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := R) (M := M))
  have hi : ∀ b : B, (∀ x ∈ s, b • q x = 0) → b • v = 0 := by
    intro b hb
    apply specialization_kernel hρ hm _ v
    have hspan : Submodule.span R (s : Set M) ≤
        (m • (⊤ : Submodule R M)).comap (ρ b) := by
      apply Submodule.span_le.mpr
      intro x hx
      exact hz (ρ b x) (by rw [hq,hb x hx])
    rw [hs] at hspan
    rintro _ ⟨x,rfl⟩
    exact hspan (Submodule.mem_top (x := x))
  obtain ⟨x,w,hw,he⟩ := remove_coordinates s q hv hi
  exact cyclic_subquotient hw he

end QV.TypeA
