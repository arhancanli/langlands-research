import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Extract one scalar action of a commuting algebra without assuming
semisimplicity. A vector pair witnesses a simple subquotient because
the left annihilator of the first vector kills the second. -/
noncomputable section
open Module LinearMap
namespace QV.Simul
variable {K D M V : Type*} [Field K] [Ring D]
  [AddCommGroup M] [Module K M] [AddCommGroup V] [Module D V]
  (ρ : D →+* Module.End K M) (Z : Set (Module.End K M))

def present (S : Submodule K M) (V : Type*) [AddCommGroup V] [Module D V] : Prop :=
  (∀ d, ∀ x ∈ S, ρ d x ∈ S) ∧ (∀ z ∈ Z, ∀ x ∈ S, z x ∈ S) ∧
  ∃ x ∈ S, ∃ v : V, v ≠ 0 ∧ ∀ d : D, ρ d x = 0 → d • v = 0

variable {ρ Z}
theorem either_piece {S : Submodule K M} (hS : present ρ Z S V)
    (p : Module.End K M)
    (hp : ∀ d x, p (ρ d x) = ρ d (p x))
    (hz : ∀ z ∈ Z, ∀ x, p (z x) = z (p x)) :
    present ρ Z (S.map p) V ∨ present ρ Z (S ⊓ ker p) V := by
  obtain ⟨hd,hz',x,hx,v,hv,hw⟩ := hS
  by_cases h : ∀ d : D, ρ d (p x) = 0 → d • v = 0
  · left
    refine ⟨?_,?_,p x,⟨x,hx,rfl⟩,v,hv,h⟩
    · rintro d _ ⟨y,hy,rfl⟩
      exact ⟨ρ d y,hd d y hy,hp d y⟩
    · rintro z he _ ⟨y,hy,rfl⟩
      exact ⟨z y,hz' z he y hy,hz z he y⟩
  right
  obtain ⟨b,hb⟩ := not_forall.mp h
  obtain ⟨he,hne⟩ := not_imp.mp hb
  refine ⟨?_,?_,ρ b x,⟨hd b _ hx,mem_ker.mpr ((hp b x).trans he)⟩,
    b • v,hne,?_⟩
  · intro d y hy
    exact ⟨hd d _ hy.1,mem_ker.mpr (by rw [hp,mem_ker.mp hy.2,map_zero])⟩
  · intro z he' y hy
    exact ⟨hz' z he' _ hy.1,mem_ker.mpr (by rw [hz z he',mem_ker.mp hy.2,map_zero])⟩
  · intro d hh
    rw [← mul_smul]
    exact hw (d*b) (by rw [map_mul,Module.End.mul_apply,hh])

theorem present_nontrivial {S : Submodule K M} (hS : present ρ Z S V) :
    Nontrivial S := by
  obtain ⟨_,_,x,hx,v,hv,hw⟩ := hS
  refine ⟨⟨⟨x,hx⟩,0,?_⟩⟩
  intro he
  have hx' : x = 0 := congrArg Subtype.val he
  exact hv (by simpa using hw 1 (by rw [hx',map_zero]))

variable [FiniteDimensional K M]

theorem minimal_present (h : present ρ Z ⊤ V) :
    ∃ S, present ρ Z S V ∧ ∀ T < S, ¬ present ρ Z T V := by
  classical
  let P := fun n : ℕ => ∃ S : Submodule K M, present ρ Z S V ∧ finrank K S = n
  have he : ∃ n, P n := ⟨_,⊤,h,rfl⟩
  obtain ⟨S,hS,hf⟩ := Nat.find_spec he
  refine ⟨S,hS,fun T ht hT => ?_⟩
  have hm : Nat.find he ≤ finrank K T := Nat.find_min' he ⟨T,hT,rfl⟩
  exact (Submodule.finrank_lt_finrank_of_lt ht).not_ge (hf.trans_le hm)

theorem proper_image {S : Submodule K M} (p : Module.End K M)
    (hp : ∀ x ∈ S, p x ∈ S) {x : M} (hx : x ∈ S) (hne : x ≠ 0) (he : p x = 0) :
    S.map p < S := by
  refine lt_of_le_not_ge (by rintro _ ⟨y,hy,rfl⟩; exact hp y hy) ?_
  intro h
  let q : S →ₗ[K] S := p.restrict hp
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨z,hz,he'⟩ := h y.property
    exact ⟨⟨z,hz⟩,Subtype.ext he'⟩
  have hi := LinearMap.injective_iff_surjective.mpr hq
  have hx' : q ⟨x,hx⟩ = q 0 := by rw [map_zero]; exact Subtype.ext he
  exact hne (congrArg Subtype.val (hi hx'))

end QV.Simul
