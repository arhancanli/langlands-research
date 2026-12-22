import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.Abel

noncomputable section
namespace QV.Polar

open Module Representation
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- Exactness on invariant vectors in all quotients of a given representation. -/
def LiftsFixed (σ : Representation k G V) : Prop :=
  ∀ (D : Subrepresentation σ) (x : V), (∀ g, σ g x - x ∈ D) →
    ∃ y ∈ σ.invariants, y - x ∈ D

def SplitSubmodules (σ : Representation k G V) : Prop :=
  ∀ D : Subrepresentation σ, ∃ E : Subrepresentation σ,
    IsCompl D.toSubmodule E.toSubmodule

theorem lift_of_split (h : SplitSubmodules ρ) : LiftsFixed ρ := by
  intro D x hx
  obtain ⟨E, hE⟩ := h D
  have hm : x ∈ D.toSubmodule ⊔ E.toSubmodule := by rw [hE.sup_eq_top]; trivial
  obtain ⟨z, hz, y, hy, he⟩ := Submodule.mem_sup.mp hm
  subst x
  refine ⟨y, ?_, ?_⟩
  · intro g
    rw [← sub_eq_zero]
    apply (Submodule.disjoint_def.mp hE.disjoint)
    · have key : ρ g y - y = (ρ g (z+y) - (z+y)) - (ρ g z - z) := by
        rw [map_add]; abel
      rw [key]
      exact D.toSubmodule.sub_mem (hx g)
        (D.toSubmodule.sub_mem (D.apply_mem_toSubmodule g hz) hz)
    · exact E.toSubmodule.sub_mem (E.apply_mem_toSubmodule g hy) hy
  · rw [show y - (z+y) = -z by abel]
    exact D.toSubmodule.neg_mem hz

/-- Differences between two projections onto the same stable space. -/
def differenceSpace (U : Subrepresentation ρ) : Subrepresentation (ρ.linHom ρ) where
  toSubmodule :=
    { carrier := {a | (∀ x, a x ∈ U) ∧ (∀ x ∈ U, a x = 0)}
      zero_mem' := ⟨fun _ => U.toSubmodule.zero_mem, fun _ _ => rfl⟩
      add_mem' := by
        intro a b ha hb
        exact ⟨fun x => U.toSubmodule.add_mem (ha.1 x) (hb.1 x),
          fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
      smul_mem' := by
        intro c a ha
        exact ⟨fun x => U.toSubmodule.smul_mem c (ha.1 x),
          fun x hx => by simp [ha.2 x hx]⟩ }
  apply_mem_toSubmodule := by
    intro g a ha
    refine ⟨fun x => U.apply_mem_toSubmodule g (ha.1 (ρ g⁻¹ x)), ?_⟩
    intro x hx
    change ρ g (a (ρ g⁻¹ x)) = 0
    rw [ha.2 _ (U.apply_mem_toSubmodule g⁻¹ hx), map_zero]

theorem fixed_retraction (h : LiftsFixed (ρ.linHom ρ)) (U : Subrepresentation ρ) :
    ∃ f ∈ (ρ.linHom ρ).invariants, (∀ x, f x ∈ U) ∧ (∀ x ∈ U, f x = x) := by
  obtain ⟨D,hd⟩ := U.toSubmodule.exists_isCompl
  let p := U.toSubmodule.projection D hd
  have hp (x : V) : p x ∈ U := (U.toSubmodule.projectionOnto D hd x).property
  have hid (x : V) (hx : x ∈ U) : p x = x := Submodule.projection_apply_of_mem_left hd hx
  have ht (g : G) : ρ.linHom ρ g p - p ∈ differenceSpace U := by
    refine ⟨fun x => U.toSubmodule.sub_mem (U.apply_mem_toSubmodule g (hp _)) (hp x), ?_⟩
    intro x hx
    change ρ g (p (ρ g⁻¹ x)) - p x = 0
    rw [hid x hx, hid _ (U.apply_mem_toSubmodule g⁻¹ hx), self_inv_apply, sub_self]
  obtain ⟨y,hy,hdiff⟩ := h (differenceSpace U) p ht
  refine ⟨y, hy, fun x => ?_, fun x hx => ?_⟩
  · have eq := U.toSubmodule.add_mem (hdiff.1 x) (hp x)
    rw [LinearMap.sub_apply, sub_add_cancel] at eq
    exact eq
  · exact (sub_eq_zero.mp (hdiff.2 x hx)).trans (hid x hx)

variable [Nontrivial V]

theorem scalar_invariants (h : finrank k (ρ.linHom ρ).invariants = 1)
    {f : V →ₗ[k] V} (hf : f ∈ (ρ.linHom ρ).invariants) : ∃ c : k, ∀ x, c • x = f x := by
  let e : (ρ.linHom ρ).invariants := ⟨LinearMap.id, by
    intro g
    ext x
    exact ρ.self_inv_apply g x⟩
  have he : e ≠ 0 := by
    intro hh
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact hx (congrArg (fun b : (ρ.linHom ρ).invariants => b.val x) hh)
  have eq := (finrank_eq_one_iff_of_nonzero e he).mp h
  have ff : (⟨f,hf⟩ : (ρ.linHom ρ).invariants) ∈ Submodule.span k {e} := by
    rw [eq]; trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ff
  exact ⟨c, fun x => congrArg (fun b : (ρ.linHom ρ).invariants => b.val x) hc⟩

theorem simple_of_ad (hl : LiftsFixed (ρ.linHom ρ))
    (h : finrank k (ρ.linHom ρ).invariants = 1) : ρ.IsIrreducible := by
  have nt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule e)
  refine IsSimpleOrder.mk fun U => ?_
  by_cases hU : U.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨f,hf,hU',hi⟩ := fixed_retraction hl U
  obtain ⟨c,hc⟩ := scalar_invariants h hf
  have eq : c = 1 := smul_left_injective k hne ((hc x).trans ((hi x hx).trans (one_smul k x).symm))
  refine Or.inr (Subrepresentation.toSubmodule_injective (show U.toSubmodule = ⊤ from ?_))
  apply top_unique
  intro v _
  have ev := hc v
  rw [eq, one_smul] at ev
  rw [ev]
  exact hU' v

theorem simple_of_semisimple_ad (hl : SplitSubmodules (ρ.linHom ρ))
    (h : finrank k (ρ.linHom ρ).invariants = 1) : ρ.IsIrreducible :=
  simple_of_ad (lift_of_split hl) h

end QV.Polar
