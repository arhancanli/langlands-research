import SAEigen

/-! Lift the specified simple factor together with a genuine character
of a commuting algebra. A vanishing ideal can be imposed on the
ambient module and survives in the chosen character. -/
noncomputable section
open Module LinearMap
namespace QV.Simul

variable {K D B M V : Type*} [Field K] [Ring D] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module D V]
  (β : B →ₐ[K] Module.End K M)

theorem scalar_character {x : M} (hx : x ≠ 0) (a : B → K)
    (ha : ∀ b, β b x = a b • x) : ∃ χ : B →ₐ[K] K, ∀ b, χ b = a b := by
  have hi := smul_left_injective K hx
  let χ : B →ₐ[K] K :=
    { toFun := a
      map_one' := by
        apply hi
        dsimp only
        rw [← ha,map_one]
        simp
      map_zero' := by
        apply hi
        dsimp only
        rw [← ha,map_zero]
        simp
      map_mul' := by
        intro b c
        apply hi
        dsimp only
        rw [← ha,map_mul,Module.End.mul_apply,ha c,map_smul,ha b,smul_smul,mul_comm]
      map_add' := by
        intro b c
        apply hi
        dsimp only
        rw [← ha,map_add,LinearMap.add_apply,ha b,ha c,add_smul]
      commutes' := by
        intro k
        apply hi
        dsimp only
        rw [← ha,β.commutes]
        rfl }
  exact ⟨χ,fun _ => rfl⟩

variable [IsAlgClosed K] [FiniteDimensional K M] (ρ : D →+* Module.End K M)

theorem joint_character (hh : present ρ (Set.range β) ⊤ V)
    (hd : ∀ b d x, β b (ρ d x) = ρ d (β b x)) :
    ∃ (χ : B →ₐ[K] K) (x : M) (v : V), x ≠ 0 ∧ v ≠ 0 ∧
      (∀ b, β b x = χ b • x) ∧ (∀ d, ρ d x = 0 → d • v = 0) := by
  have hz : ∀ b ∈ Set.range β, ∀ z ∈ Set.range β, ∀ x, b (z x) = z (b x) := by
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ x
    have he := congrArg β (mul_comm b c)
    rw [map_mul,map_mul] at he
    exact DFunLike.congr_fun he x
  obtain ⟨S,hS,he⟩ := select_joint_scalar hh (by rintro _ ⟨b,rfl⟩; exact hd b) hz
  obtain ⟨_,_,x,hx,v,hv,hw⟩ := hS
  have hn : x ≠ 0 := by
    intro h
    exact hv (by simpa using hw 1 (by simp [h]))
  have hh' (b : B) : ∃ a : K, β b x = a • x := by
    obtain ⟨a,ha⟩ := he (β b) ⟨b,rfl⟩
    exact ⟨a,ha x hx⟩
  choose a ha using hh'
  obtain ⟨χ,hχ⟩ := scalar_character β hn a ha
  exact ⟨χ,x,v,hn,hv,fun b => by rw [hχ,ha],hw⟩

variable [Module D M]

omit [IsAlgClosed K] [FiniteDimensional K M] in
theorem from_subquotient (hr : ∀ d x, ρ d x = d • x)
    (hV : ∃ S : Submodule D M, ∃ g : S →ₗ[D] V, Function.Surjective g)
    [Nontrivial V] : present ρ (Set.range β) ⊤ V := by
  obtain ⟨S,g,hg⟩ := hV
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨x,hx⟩ := hg v
  refine ⟨by simp,by simp,x,by simp,v,hv,fun d hd => ?_⟩
  rw [hr] at hd
  have h : d • x = 0 := Subtype.ext hd
  rw [← hx,← map_smul,h,map_zero]

theorem joint_subquotient [IsSimpleModule D V]
    (hr : ∀ d x, ρ d x = d • x)
    (hV : ∃ S : Submodule D M, ∃ g : S →ₗ[D] V, Function.Surjective g)
    (hd : ∀ b d x, β b (ρ d x) = ρ d (β b x)) (J : Ideal B)
    (hJ : ∀ b ∈ J, β b = 0) :
    ∃ (χ : B →ₐ[K] K) (x : M) (v : V), (∀ b ∈ J, χ b = 0) ∧ x ≠ 0 ∧ v ≠ 0 ∧
      (∀ b, β b x = χ b • x) ∧ (∀ d : D, d • x = 0 → d • v = 0) := by
  let _ := IsSimpleModule.nontrivial D V
  obtain ⟨χ,x,v,hx,hv,hb,hw⟩ := joint_character β ρ (from_subquotient β ρ hr hV) hd
  refine ⟨χ,x,v,fun b h => ?_,hx,hv,hb,by simpa only [hr] using hw⟩
  apply smul_left_injective K hx
  dsimp only
  rw [← hb,hJ b h,zero_smul]
  rfl

end QV.Simul
