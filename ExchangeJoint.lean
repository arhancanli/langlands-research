import Mathlib.GroupTheory.Goursat

/-! The joint image and its projection to the adjoint rank-one group.
The application uses algebraic group points over an algebraically closed field. -/
namespace QV.Exchange
variable {A S P : Type*} [Group A] [Group S] [Group P]

theorem full_product (I : Subgroup (A × S))
    (hA : Function.Surjective (Prod.fst ∘ I.subtype))
    (hF : I.goursatSnd = ⊤) : I = ⊤ := by
  apply (I.eq_top_iff').mpr
  rintro ⟨a, s⟩
  obtain ⟨⟨⟨b, t⟩, ht⟩, rfl'⟩ := hA a
  change b = a at rfl'
  subst b
  have hk : (1, t⁻¹ * s) ∈ I := Subgroup.mem_goursatSnd.mp (by simp [hF])
  simpa using I.mul_mem ht hk

theorem descended (I : Subgroup (A × S)) (p : S →* P)
    (hA : Function.Surjective (Prod.fst ∘ I.subtype))
    (hF : I.goursatSnd ≤ p.ker) :
    ∃ d : A →* P, ∀ (x : A × S), x ∈ I → d x.1 = p x.2 := by
  let a := (MonoidHom.fst A S).comp I.subtype
  let b := p.comp ((MonoidHom.snd A S).comp I.subtype)
  have h : a.ker ≤ b.ker := by
    rintro ⟨⟨u,v⟩, h⟩ hu
    change u = 1 at hu
    subst u
    exact hF (Subgroup.mem_goursatSnd.mpr h)
  have hf : Function.Surjective a := hA
  refine ⟨(a.liftOfSurjective hf) ⟨b,h⟩, fun x hx => ?_⟩
  exact a.liftOfRightInverse_comp_apply (Function.surjInv hf)
    (Function.rightInverse_surjInv hf) ⟨b,h⟩ ⟨x,hx⟩

theorem joint_alternative (I : Subgroup (A × S)) (p : S →* P)
    (hp : Function.Surjective p)
    (hproper : ∀ N : Subgroup S, N.Normal → N ≠ ⊤ → N ≤ p.ker)
    (hA : Function.Surjective (Prod.fst ∘ I.subtype))
    (hS : Function.Surjective (Prod.snd ∘ I.subtype)) :
    I = ⊤ ∨ ∃ d : A →* P, Function.Surjective d ∧
      ∀ x : A × S, x ∈ I → d x.1 = p x.2 := by
  by_cases h : I.goursatSnd = ⊤
  · exact Or.inl (full_product I hA h)
  obtain ⟨d,hd⟩ := descended I p hA (hproper _ (Subgroup.normal_goursatSnd hS) h)
  refine Or.inr ⟨d,?_,hd⟩
  intro y
  obtain ⟨s,rfl⟩ := hp y
  obtain ⟨z,rfl⟩ := hS s
  exact ⟨z.val.1, hd z.val z.property⟩

end QV.Exchange
