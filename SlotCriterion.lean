import SlotType

noncomputable section
namespace QV.Lifting

open LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- On a stable subspace the entire radical pairs to zero. -/
theorem stable_trace_zero (A : Module.End k V) (W : Submodule k V)
    (h : ∀ w ∈ W, A w ∈ W) {X : Module.End k V} (hx : radicalBlock W X) :
    trace k V (A * X) = 0 := by
  have hax : radicalBlock W (A * X) := by
    refine ⟨fun v => h _ (hx.1 v), ?_⟩
    intro v hv
    simp [hx.2 v hv]
  have hn : IsNilpotent (A * X) := ⟨2, by rw [pow_two, radical_square W hax hax]⟩
  exact isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hn)

variable [FiniteDimensional k V]

/-- A single nontrivial additive character suffices, even over a nonprime field.
Only its values at zero and one point outside its kernel are used. -/
theorem radical_iff {B : Type*} (ψ : k → B) (hn : ∃ c, ψ c ≠ ψ 0)
    (A : Module.End k V) (W : Submodule k V) :
    (∃ X : Module.End k V, radicalBlock W X ∧ ψ (trace k V (A * X)) ≠ ψ 0) ↔
      ∃ w ∈ W, A w ∉ W := by
  constructor
  · rintro ⟨X,hx,hne⟩
    by_contra! h
    exact hne (congrArg ψ (stable_trace_zero A W h hx))
  · exact character_detects ψ (ψ 0) hn A W

/-- Detection at every proper block is equivalent to irreducibility. -/
theorem all_blocks_iff {B : Type*} (ψ : k → B) (hn : ∃ c, ψ c ≠ ψ 0)
    (A : Module.End k V) :
    (∀ W : Submodule k V, W ≠ ⊥ → W ≠ ⊤ →
      ∃ X : Module.End k V, radicalBlock W X ∧ ψ (trace k V (A * X)) ≠ ψ 0) ↔
    (∀ W : Submodule k V, (∀ w ∈ W, A w ∈ W) → W = ⊥ ∨ W = ⊤) := by
  constructor
  · intro hh W h
    by_contra! hbad
    obtain ⟨w,hw,hne⟩ := (radical_iff ψ hn A W).mp (hh W hbad.1 hbad.2)
    exact hne (h w hw)
  · intro hh W h0 h1
    apply (radical_iff ψ hn A W).mpr
    by_contra! h
    exact h1 ((hh W h).resolve_left h0)

end QV.Lifting
