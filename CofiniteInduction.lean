import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.Defs

noncomputable section
namespace QV.Cofinite

/-! In a quadratic induction with a ramified character at only
one of the two split places, inertia separates the two axes.
Any invariant subspace then contains either both axes or neither. -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : Type*} (r : G → V → V)

def SimpleAction : Prop :=
  ∀ U : Submodule K V, (∀ g x, x ∈ U → r g x ∈ U) → U = ⊥ ∨ U = ⊤

variable (S : Submodule K (V × V))

def leftAxis := S.comap (LinearMap.inl K V V)

theorem mem_leftAxis (x : V) : x ∈ leftAxis S ↔ (x, (0 : V)) ∈ S := Iff.rfl

theorem isolate (odd : (2:K) ≠ 0)
    (mark : ∀ x y : V, (x,y) ∈ S → (x,-y) ∈ S)
    (x y : V) (h : (x,y) ∈ S) : x ∈ leftAxis S := by
  rw [mem_leftAxis]
  have hx : ((2:K) • x, (0:V)) ∈ S := by
    simpa [two_smul] using S.add_mem h (mark x y h)
  simpa [smul_smul,odd] using S.smul_mem (2:K)⁻¹ hx

theorem left_full (act : SimpleAction (K:=K) r)
    (under : ∀ g x, (x,(0:V)) ∈ S → (r g x,(0:V)) ∈ S)
    (x : V) (ne : x ≠ 0) (hx : x ∈ leftAxis S) : leftAxis S = ⊤ := by
  rcases act (leftAxis S) (fun g y h => under g y h) with z|t
  · rw [z] at hx
    exact (ne hx).elim
  · exact t

theorem both_axes (A B : V ≃ₗ[K] V)
    (swap : ∀ x y, (x,y) ∈ S → (A y,B x) ∈ S)
    (full : leftAxis S = ⊤) : S = ⊤ := by
  have l (x : V) : (x,(0:V)) ∈ S := by
    rw [← mem_leftAxis,full]
    exact Submodule.mem_top
  rw [eq_top_iff]
  rintro ⟨x,y⟩ _
  have right : ((0:V),y) ∈ S := by
    simpa using swap (B.symm y) 0 (l _)
  simpa using S.add_mem (l x) right

theorem quadratic_irred (act : SimpleAction (K:=K) r) (odd : (2:K) ≠ 0)
    (under : ∀ g x, (x,(0:V)) ∈ S → (r g x,(0:V)) ∈ S)
    (mark : ∀ x y : V, (x,y) ∈ S → (x,-y) ∈ S)
    (A B : V ≃ₗ[K] V) (swap : ∀ x y, (x,y) ∈ S → (A y,B x) ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases z : S = ⊥
  · exact Or.inl z
  right
  apply both_axes S A B swap
  obtain ⟨⟨x,y⟩,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun h => n (Prod.ext hx h)
    exact left_full r S act under (A y) (by simpa using hy)
      (isolate S odd mark _ _ (swap _ _ m))
  · exact left_full r S act under x hx (isolate S odd mark _ _ m)

end QV.Cofinite
