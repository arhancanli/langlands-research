import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Ratios from a subspace of dimension strictly greater than half. -/
namespace QV.PrimeTest
open Module Submodule

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

theorem space_ratio (V : Submodule k E) (hv : finrank k E < 2*finrank k V)
    (x : E) (hx : x≠0) : ∃ a ∈ V, ∃ b ∈ V, a ≠ 0 ∧ b ≠ 0 ∧ x*b = a := by
  let f := LinearMap.mul k E x
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel₀ hx h
  let W := V.map f
  have hw : finrank k V = finrank k W := (Submodule.equivMapOfInjective f hi V).finrank_eq
  have hn : V ⊓ W ≠ ⊥ := by
    intro h
    have ht := finrank_sup_add_finrank_inf_eq V W
    rw [h] at ht
    have hb : finrank k (⊥ : Submodule k E) = 0 := by simp
    have := (V ⊔ W).finrank_le
    omega
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨ha',hw'⟩ := mem_inf.mp ha
  obtain ⟨b,hb,he⟩ := mem_map.mp hw'
  exact ⟨a,ha',b,hb,ha0,fun h => ha0 (he.symm.trans (by rw [h,map_zero])),he⟩

omit [FiniteDimensional k E] in
theorem partial_powers (B : PowerBasis k E) (m : ℕ) (hm : m ≤ B.dim) :
    LinearIndependent k (fun i : Fin m => B.gen ^ i.val) := by
  let f : Fin m → Fin B.dim := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
  have hi : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun a : Fin B.dim => a.val) h)
  have he : (fun i : Fin m => B.gen ^ i.val) = B.basis ∘ f := by
    funext i
    rw [Function.comp_apply,B.basis_eq_pow]
  rw [he]
  exact B.basis.linearIndependent.comp f hi

def polySpace (k : Type*) [Field k] [Algebra k E] (c : E) (m : ℕ) :=
  span k (Set.range (fun i : Fin m => c^i.val))

theorem power_ratio (B : PowerBasis k E) (hn : 2 ≤ B.dim) (x : E) (hx : x≠0) :
    ∃ a ∈ polySpace k B.gen (B.dim/2+1), ∃ b ∈ polySpace k B.gen (B.dim/2+1),
      a≠0 ∧ b≠0 ∧ x*b=a := by
  apply space_ratio _ _ x hx
  unfold polySpace
  rw [finrank_span_eq_card (partial_powers B _ (by omega)),Fintype.card_fin,B.finrank]
  omega

theorem tame_recovery {G : Type*} [Monoid G] (B : PowerBasis k E) (hn : 2 ≤ B.dim)
    (χ : E → G) (hm : ∀ x y, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x * χ y)
    (hp : ∀ f : Fin (B.dim/2+1) → k, (∑ i, f i • B.gen ^ i.val) ≠ 0 →
          χ (∑ i, f i • B.gen ^ i.val)=1)
    (x : E) (hx : x≠0) : χ x=1 := by
  have aux : ∀ y ∈ polySpace k B.gen (B.dim/2+1), y ≠ 0 → χ y=1 := by
    intro y hy hy'
    obtain ⟨f,rfl⟩ := (mem_span_range_iff_exists_fun k).mp hy
    exact hp f hy'
  obtain ⟨a,ha,b,hb,ha',hb',he⟩ := power_ratio B hn x hx
  have h := hm x b hx hb'
  rw [he,aux a ha ha',aux b hb hb',mul_one] at h
  exact h.symm

end QV.PrimeTest
