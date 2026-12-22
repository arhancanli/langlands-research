import TASimple

/-! Return from a vector in an auxiliary module to the special
fibre of the original faithful module. No semisimplicity is assumed
for either module, and the central ideal need only kill one vector. -/
noncomputable section
open Polynomial LinearMap Finset
namespace QV.Simul

variable {B C D M N V : Type*} [CommRing B] [Ring C] [Algebra B C] [Ring D]
  [AddCommGroup M] [Module B M] [Module.Finite B M]
  [AddCommGroup N] [Module C N]
  [AddCommGroup V] [Module D V] [IsSimpleModule D V]
  {ρ : C →ₐ[B] Module.End B M} {m : Ideal B}
  {ι : D →+* C}

theorem scalar_on_cyclic {x : N} (hx : ∀ b ∈ m, algebraMap B C b • x = 0)
    (a : C) (b : B) (hb : b ∈ m) : algebraMap B C b • a • x = 0 := by
  rw [← mul_smul,Algebra.commutes,mul_smul,hx b hb,smul_zero]

theorem vector_nilpotent (hρ : Function.Injective ρ) {x : N}
    (hx : ∀ b ∈ m, algebraMap B C b • x = 0)
    {a : C} (ha : range (ρ a) ≤ m • (⊤ : Submodule B M)) :
    ∃ k : ℕ, (a^k) • x = 0 := by
  obtain ⟨p,hp,hc,he⟩ := TypeA.end_polynomial_lift hρ ha
  have h : aeval a p • x = 0 := by rw [he,zero_smul]
  rw [aeval_eq_sum_range,sum_range_succ,add_smul,sum_smul] at h
  have hz : (∑ i ∈ Finset.range p.natDegree, (p.coeff i • a^i) • x) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [Algebra.smul_def,mul_smul]
    exact scalar_on_cyclic hx _ _ (hc i (mem_range.mp hi))
  rw [hz,zero_add,hp.coeff_natDegree,one_smul] at h
  exact ⟨_,h⟩

theorem witness_kernel (hρ : Function.Injective ρ) {x : N} {v : V}
    (hx : ∀ b ∈ m, algebraMap B C b • x = 0)
    (hw : ∀ d, ι d • x = 0 → d • v = 0)
    {a : D} (ha : range (ρ (ι a)) ≤ m • (⊤ : Submodule B M)) :
    a • v = 0 := by
  by_contra h
  obtain ⟨b,hb⟩ := IsSimpleModule.toSpanSingleton_surjective D h v
  change b • (a • v) = v at hb
  have hr : range (ρ (ι (b*a))) ≤ m • (⊤ : Submodule B M) := by
    rw [map_mul,map_mul]
    rintro _ ⟨y,rfl⟩
    have hle := Submodule.smul_comap_le_comap_smul (ρ (ι b)) ⊤ m
    rw [Submodule.comap_top] at hle
    exact hle (ha ⟨y,rfl⟩)
  obtain ⟨k,hk⟩ := vector_nilpotent hρ hx hr
  have he (j : ℕ) : (b*a)^j • v = v := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_smul,ih,mul_smul,hb]
  have h0 := hw ((b*a)^k) (by rw [map_pow];exact hk)
  rw [he] at h0
  exact h (by rw [h0,smul_zero])

theorem witness_subquotient {Q : Type*} [AddCommGroup Q] [Module D Q]
    (hρ : Function.Injective ρ) {x : N} {v : V} (hv : v ≠ 0)
    (hx : ∀ b ∈ m, algebraMap B C b • x = 0)
    (hw : ∀ d, ι d • x = 0 → d • v = 0)
    (q : M → Q) (hq : ∀ d y, q (ρ (ι d) y) = d • q y)
    (hz : ∀ y, q y = 0 → y ∈ m • (⊤ : Submodule B M)) :
    ∃ S : Submodule D Q, ∃ g : S →ₗ[D] V, Function.Surjective g := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := B) (M := M)
  have hi : ∀ d : D, (∀ y ∈ s, d • q y = 0) → d • v = 0 := by
    intro d hd
    apply witness_kernel hρ hx hw
    have hspan : Submodule.span B (s : Set M) ≤
        (m • (⊤ : Submodule B M)).comap (ρ (ι d)) := by
      apply Submodule.span_le.mpr
      intro y hy
      exact hz (ρ (ι d) y) (by rw [hq,hd y hy])
    rw [hs] at hspan
    rintro _ ⟨y,rfl⟩
    exact hspan (Submodule.mem_top (x := y))
  obtain ⟨y,w,hw',he⟩ := TypeA.remove_coordinates s q hv hi
  exact TypeA.cyclic_subquotient hw' he

end QV.Simul
