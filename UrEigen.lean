import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Realization of a character on the algebraic dual of a finite module.
The same statement with a nonzero submodule tests for an eigenfunctional
annihilating a prescribed family of compact functions. -/

namespace QV.Unramified
open scoped Pointwise
variable {K R M : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

def eigen (y : R →ₐ[K] K) (f : M →ₗ[K] K) : Prop :=
  ∀ (a : R) (x : M), f (a • x) = y a * f x

def supported (y : R →ₐ[K] K) (N : Submodule R M) : Prop :=
  ∀ a : R, (∀ x : M, a • x ∈ N) → y a = 0

omit [Module K M] [IsScalarTower K R M] in
theorem proper_relations [Module.Finite R M] (y : R →ₐ[K] K) (N : Submodule R M)
    (h : supported y N) : N ⊔ RingHom.ker y • (⊤ : Submodule R M) ≠ ⊤ := by
  intro hh
  obtain ⟨a, ha, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := RingHom.ker y) (N := N) (N' := ⊤) (P := ⊤)
    Module.Finite.fg_top le_rfl hh.ge
  have hz := h a (fun x => hle ⟨x, Submodule.mem_top, rfl⟩)
  rw [RingHom.mem_ker, map_sub, hz, map_one] at ha
  exact zero_ne_one (sub_eq_zero.mp ha)

theorem eigen_at (y : R →ₐ[K] K) (N : Submodule R M) {x : M}
    (hx : x ∉ N ⊔ RingHom.ker y • (⊤ : Submodule R M)) :
    ∃ f : M →ₗ[K] K, eigen y f ∧ f x = 1 ∧ ∀ z ∈ N, f z = 0 := by
  let S := N ⊔ RingHom.ker y • (⊤ : Submodule R M)
  let U := S.restrictScalars K
  have hn : U.mkQ x ≠ 0 := by
    intro he
    exact hx ((Submodule.Quotient.mk_eq_zero U).mp he)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hn
  let f := g.comp U.mkQ
  have van : ∀ z ∈ S, f z = 0 := by
    intro z hz
    have he : U.mkQ z = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hz
    rw [show f = g.comp U.mkQ from rfl, LinearMap.comp_apply, he, map_zero]
  refine ⟨f, ?_, hg, fun z hz => van z ((show N ≤ S from le_sup_left) hz)⟩
  intro a b
  have he : a - algebraMap K R (y a) ∈ RingHom.ker y := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hz := van ((a - algebraMap K R (y a)) • b)
    ((show RingHom.ker y • (⊤ : Submodule R M) ≤ S from le_sup_right)
      (Submodule.smul_mem_smul he Submodule.mem_top))
  rw [sub_smul, IsScalarTower.algebraMap_smul, map_sub, f.map_smul (y a) b, smul_eq_mul] at hz
  exact sub_eq_zero.mp hz

theorem support_iff_dual [Module.Finite R M] (y : R →ₐ[K] K) (N : Submodule R M) :
    supported y N ↔
      ∃ f : M →ₗ[K] K, eigen y f ∧ f ≠ 0 ∧ ∀ z ∈ N, f z = 0 := by
  constructor
  · intro h
    have ex : ∃ x : M, x ∉ N ⊔ RingHom.ker y • (⊤ : Submodule R M) := by
      by_contra! he
      exact proper_relations y N h (top_unique (fun x _ => he x))
    obtain ⟨x, hx⟩ := ex
    obtain ⟨f, hf, he, hn⟩ := eigen_at y N (x := x) hx
    exact ⟨f, hf, fun hz => by simp [hz] at he, hn⟩
  · rintro ⟨f, hf, hn, hv⟩ a ha
    by_contra h
    apply hn
    ext x
    have he := hv _ (ha x)
    rw [hf a x] at he
    exact (mul_eq_zero.mp he).resolve_left h

theorem from_regular_submodule [Module.Finite R M]
    (y : R →ₐ[K] K) (v : M) (hv : Function.Injective (fun a : R => a • v)) :
    ∃ f : M →ₗ[K] K, eigen y f ∧ f ≠ 0 := by
  have hs : supported y (⊥ : Submodule R M) := by
    intro a ha
    have e : a = 0 := hv ((show a • v = 0 from ha v).trans (zero_smul R v).symm)
    rw [e, map_zero]
  obtain ⟨f, hf, hn, -⟩ := (support_iff_dual _ _).mp hs
  exact ⟨f, hf, hn⟩

end QV.Unramified
