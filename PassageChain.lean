import PassageFan

noncomputable section
namespace QV.Passage

/-! Propagation along the regular subdivision. There is no need to
choose compatible comparison maps for distinct paths. -/

def Quot (U V : Type*) : Prop := ∃ f : U → V, Function.Surjective f

theorem trans {U V W : Type*} (p : Quot U V) (q : Quot V W) : Quot U W := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨g ∘ f,k.comp h⟩

theorem propagate {s : List Test} (left right : Ray → Type*)
    (corner : ∀ a b, sector s a b → Quot (right a) (left b))
    (cross : ∀ a b, Quot (left (mid a b)) (right (mid a b)))
    {u v : Ray} (h : Fan s u v) : Quot (right u) (left v) := by
  induction h with
  | atom a b h => exact corner a b h
  | cut a b _ _ hl hr => exact trans (trans hl (cross a b)) hr

theorem zero_transfer (s : List Test) (left right : Ray → Type*)
    (corner : ∀ a b, sector s a b → Quot (right a) (left b))
    (cross : ∀ a b, Quot (left (mid a b)) (right (mid a b)))
    (h : Subsingleton (right ⟨1,0⟩)) : Subsingleton (left ⟨0,1⟩) := by
  obtain ⟨f,hf⟩ := propagate left right corner cross (resolve s)
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  exact congrArg f (h.elim a b)

/- The induction used to descend a comparison through finite covers.
For the cone on a sheaf, C^n(S) = C^(n-1)(coker(S → A S)). -/

theorem dimension_shift {Obj : Type*} (z : ℤ → Obj → Prop) (base : ℤ)
    (below : ∀ i, i < base → ∀ A, z i A)
    (step : ∀ A, ∃ B, ∀ i, z (i-1) B → z i A) (i : ℤ) (A : Obj) : z i A := by
  by_cases h : i < base
  · exact below i h A
  obtain ⟨B,hh⟩ := step A
  exact hh i (dimension_shift z base below step (i-1) B)
termination_by (i-base+1).toNat
decreasing_by omega

end QV.Passage
