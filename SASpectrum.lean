import SAReturn
import SACharacter

/-! Return the specified simple action to a central specialization of
the original module. The auxiliary one-place fibre can have nilpotents. -/
noncomputable section
open LinearMap Module
namespace QV.Simul
variable {K B C D M N V : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Ring C] [Algebra B C] [Ring D]
    [AddCommGroup M] [Module B M] [Module.Finite B M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [Module C N] [Module D N]
    [AddCommGroup V] [Module D V] [IsSimpleModule D V]

theorem joint_specialization
    (ι : D →+* C) (ρ : C →ₐ[B] Module.End B M) (hρ : Function.Injective ρ)
    (β : B →ₐ[K] Module.End K N) (δ : D →+* Module.End K N)
    (hb : ∀ b x, β b x = algebraMap B C b • x)
    (hd : ∀ d x, δ d x = d • x) (hi : ∀ (d : D) (x : N), d • x = ι d • x)
    (J : Ideal B) (hj : ∀ b ∈ J, β b = 0)
    (hv : ∃ S : Submodule D N, ∃ g : S →ₗ[D] V, Function.Surjective g) :
    ∃ χ : B →ₐ[K] K, J ≤ RingHom.ker χ ∧
      ∀ (Q : Type*) [AddCommGroup Q] [Module D Q] (q : M → Q),
      (∀ d y, q (ρ (ι d) y) = d • q y) →
      (∀ y, q y = 0 → y ∈ (RingHom.ker χ) • (⊤ : Submodule B M)) →
      ∃ S : Submodule D Q, ∃ g : S →ₗ[D] V, Function.Surjective g := by
  have he : ∀ b d x, β b (δ d x) = δ d (β b x) := by
    intro b d x
    rw [hb,hd,hd,hb,hi,hi,← mul_smul,Algebra.commutes,mul_smul]
  obtain ⟨χ,x,v,hJ,_,hv',hb',hw⟩ := joint_subquotient β δ hd hv he J hj
  refine ⟨χ,fun b h => RingHom.mem_ker.mpr (hJ b h),?_⟩
  intro Q _ _ q hq hz
  apply witness_subquotient (x := x) hρ hv' _ _ q hq hz
  · intro b h
    rw [← hb,hb',RingHom.mem_ker.mp h,zero_smul]
  · intro d h
    exact hw d (by rw [hi]; exact h)

end QV.Simul
