import RecoverySplit

/-! Over the complex numbers, equality of finite-group characters suffices
for equivalence. Use a nonzero intertwiner and induction on the residual kernel. -/
noncomputable section
open Module Representation
namespace QV.Recovery

variable {G : Type*} [Group G] [Finite G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

theorem nonzero_map (h : ρ.character = σ.character) (hp : 0 < finrank ℂ V) :
    ∃ f : IntertwiningMap ρ σ, f ≠ 0 := by
  let := Fintype.ofFinite G
  have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have he : (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = finrank ℂ (IntertwiningMap ρ ρ) := by
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank,
        ← card_inv_mul_sum_char_mul_char_eq_finrank, h]
  have he' := Nat.cast_injective (R := ℂ) he
  apply (finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  rw [he',finrank_pos_iff_exists_ne_zero]
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hp
  refine ⟨IntertwiningMap.id ρ,fun he => hx ?_⟩
  exact DFunLike.congr_fun he x

omit [Finite G] [FiniteDimensional ℂ W] in
theorem ker_lt {f : IntertwiningMap ρ σ} (hf : f ≠ 0) :
    finrank ℂ f.ker.toSubmodule < finrank ℂ V := by
  apply Submodule.finrank_lt
  intro hk
  apply hf
  apply DFunLike.ext
  intro x
  have hx : x ∈ f.ker.toSubmodule := by rw [hk]; trivial
  exact hx

omit [Finite G] in
theorem zero_iso (h : ρ.character = σ.character) (hz : finrank ℂ V = 0) :
    Nonempty (ρ.Equiv σ) := by
  have he := congrFun h 1
  rw [char_one,char_one,hz,Nat.cast_zero,eq_comm,Nat.cast_eq_zero] at he
  let := finrank_zero_iff.mp hz
  let := finrank_zero_iff.mp he
  exact ⟨(0 : IntertwiningMap ρ σ).ofBijective
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩

theorem character_iso (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  generalize hv : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    by_cases hz : finrank ℂ V = 0
    · exact zero_iso h hz
    obtain ⟨f,hf⟩ := nonzero_map h (Nat.pos_of_ne_zero hz)
    obtain ⟨T,hT⟩ := exists_isCompl f.ker
    obtain ⟨U,hU⟩ := exists_isCompl f.range
    have hr := residual h f hT.symm hU
    obtain ⟨d⟩ := ih _ (hv ▸ ker_lt hf) hr rfl
    exact ⟨(splitEquiv hT.symm).symm.trans
      ((join (ontoRange f hT.symm) d).trans (splitEquiv hU))⟩

theorem recover_iso (A : Subgroup G) [A.Normal] [Group.IsNilpotent (G ⧸ A)]
    (hc : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (ht : tested ρ σ) :
    Nonempty (ρ.Equiv σ) :=
  character_iso (tested_traces ρ σ A hc ht)

end QV.Recovery
