import Mathlib.Data.Nat.Basic

noncomputable section
namespace QV.Triangle

/-! Exact tilings of finite intervals by symmetric-power lists.
The coordinates label individual monomials, so a repeated
weight in one tile is already a violation of uniqueness. -/

abbrev Starts := Bool → ℕ → Prop
abbrev Region := ℕ → Prop

def cell (m : ℕ) : Bool → ℕ → ℕ → Prop
  | true, i,j => j ≤ i ∧ i ≤ m
  | false,i,j => i ≤ j ∧ j ≤ m

structure Layout (a b m : ℕ) (T : Starts) (S : Region) : Prop where
  inside : ∀ {o u i j}, T o u → cell m o i j → S (u+i*a+j*b)
  full : ∀ {v}, S v → ∃ o u i j, T o u ∧ cell m o i j ∧ u+i*a+j*b = v
  unique : ∀ {o p u v i j l r}, T o u → cell m o i j →
    T p v → cell m p l r → u+i*a+j*b = v+l*a+r*b → o=p ∧ u=v ∧ i=l ∧ j=r

def tiled (a b m : ℕ) (S : Region) := ∃ T : Starts, Layout a b m T S

def interval (a b m : ℕ) := ∃ L : ℕ, 0 < L ∧ tiled a b m (fun x => x < L)

variable {a b m : ℕ} {S R : Region}

theorem transport (h : tiled a b m S) (same : ∀ x, S x ↔ R x) : tiled a b m R := by
  have : S = R := funext fun x => propext (same x)
  exact this ▸ h

theorem tiled_empty : tiled a b m (fun _ => False) := by
  refine ⟨fun _ _ => False, ?_⟩
  constructor
  · intro _ _ _ _ h; contradiction
  · intro _ h; contradiction
  · intro _ _ _ _ _ _ _ _ h; contradiction

theorem disjoint_union (h : tiled a b m S) (g : tiled a b m R)
    (apart : ∀ x, S x → R x → False) : tiled a b m (fun x => S x ∨ R x) := by
  obtain ⟨U,f⟩ := h
  obtain ⟨V,d⟩ := g
  refine ⟨fun o u => U o u ∨ V o u,?_⟩
  constructor
  · intro o u i j t c
    exact t.imp (fun w => f.inside w c) (fun w => d.inside w c)
  · intro v t
    rcases t with s|r
    · obtain ⟨o,u,i,j,w,c,e⟩ := f.full s
      exact ⟨o,u,i,j,Or.inl w,c,e⟩
    · obtain ⟨o,u,i,j,w,c,e⟩ := d.full r
      exact ⟨o,u,i,j,Or.inr w,c,e⟩
  · intro o p u v i j l r w c z k e
    rcases w with w|w <;> rcases z with z|z
    · exact f.unique w c z k e
    · exact (apart _ (e ▸ f.inside w c) (d.inside z k)).elim
    · exact (apart _ (f.inside z k) (e ▸ d.inside w c)).elim
    · exact d.unique w c z k e

theorem disjoint_family {I : Type*} (R : I → Region) (h : ∀ i, tiled a b m (R i))
    (apart : ∀ i j x, R i x → R j x → i = j) :
    tiled a b m (fun x => ∃ i, R i x) := by
  let T (i : I) := Classical.choose (h i)
  have d (i : I) : Layout a b m (T i) (R i) := Classical.choose_spec (h i)
  refine ⟨fun o u => ∃ i, T i o u, ?_⟩
  constructor
  · intro o u i j w c
    obtain ⟨s,w⟩ := w
    exact ⟨s,(d s).inside w c⟩
  · intro v w
    obtain ⟨s,w⟩ := w
    obtain ⟨o,u,i,j,t,c,e⟩ := (d s).full w
    exact ⟨o,u,i,j,⟨s,t⟩,c,e⟩
  · intro o p u v i j l r w c z k e
    obtain ⟨s,w⟩ := w
    obtain ⟨t,z⟩ := z
    have eq := apart s t _ (show R s (v+l*a+r*b) from e ▸ (d s).inside w c)
      ((d t).inside z k)
    subst t
    exact (d s).unique w c z k e

theorem translated (h : tiled a b m S) (y : ℕ) :
    tiled a b m (fun x => ∃ z, S z ∧ y+z = x) := by
  obtain ⟨T,d⟩ := h
  refine ⟨fun o u => ∃ w, T o w ∧ y+w = u,?_⟩
  constructor
  · intro o u i j w c
    obtain ⟨t,w,rfl⟩ := w
    exact ⟨_,d.inside w c, by omega⟩
  · intro v w
    obtain ⟨z,r,rfl⟩ := w
    obtain ⟨o,u,i,j,t,c,e⟩ := d.full r
    exact ⟨o,y+u,i,j,⟨u,t,rfl⟩,c,by omega⟩
  · intro o p u v i j l r w c z k e
    obtain ⟨s,w,rfl⟩ := w
    obtain ⟨t,z,rfl⟩ := z
    obtain ⟨e1,e2,e3,e4⟩ := d.unique w c z k (by omega)
    exact ⟨e1,by omega,e3,e4⟩

end QV.Triangle
