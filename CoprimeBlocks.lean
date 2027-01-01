import CoprimeCocycle
import Mathlib.Algebra.Module.Pi

namespace QV.Coprime

variable {k A B G V I : Type*} [Field k] [Group A] [Group B] [Fintype B] [Group G]
    [AddCommGroup V] [Module k V]

/-- The image may be a quotient of the product. On the first factor
the action on matrices of blocks is entrywise. -/
theorem image_vanishing (R : G →* Module.End k (I → V))
    (r : A →* Module.End k V) (nz : (Fintype.card B : k) ≠ 0)
    (f : A × B →* G) (onto : Function.Surjective f)
    (blocks : ∀ a v i, R (f (a,1)) v i = r a (v i))
    (vanish : ∀ c : A → V, (∀ a b, c (a*b) = c a + r a (c b)) →
      ∃ x, ∀ a, c a = r a x - x)
    (c : G → I → V) (coc : ∀ g h, c (g*h) = c g + R g (c h)) :
    ∃ x, ∀ g, c g = R g x - x := by
  have first (d : A → I → V) (hd : ∀ a b, d (a*b) = d a + (R.comp f) (a,1) (d b)) :
      ∃ x, ∀ a, d a = (R.comp f) (a,1) x - x := by
    have one (i : I) : ∃ x, ∀ a, d a i = r a x - x := by
      apply vanish (fun a => d a i)
      intro a b
      rw [hd, Pi.add_apply, MonoidHom.comp_apply, blocks]
    choose x hx using one
    refine ⟨x,fun a => ?_⟩
    funext i
    rw [Pi.sub_apply, MonoidHom.comp_apply, blocks,hx]
  obtain ⟨x,hx⟩ := product_vanishing (R.comp f) nz first (fun g => c (f g))
    (by intro a b; rw [map_mul,coc,MonoidHom.comp_apply])
  refine ⟨x,?_⟩
  intro g
  obtain ⟨a,rfl⟩ := onto g
  exact hx a

end QV.Coprime
