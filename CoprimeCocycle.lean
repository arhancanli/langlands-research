import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace QV.Coprime

variable {k A B V : Type*} [Field k] [Group A] [Group B] [Fintype B]
    [AddCommGroup V] [Module k V]

/-- Only the second factor is averaged. The order of the first
factor and the rank of the representation may vanish in the field. -/
theorem average (R : A × B →* Module.End k V)
    (nz : (Fintype.card B : k) ≠ 0)
    (c : A × B → V) (coc : ∀ g h, c (g*h) = c g + R g (c h))
    (zero : ∀ a, c (a,1) = 0) :
    ∃ x, ∀ g, c g = R g x - x := by
  let v := ∑ b : B, c (1,b)
  refine ⟨-((Fintype.card B : k)⁻¹ • v), ?_⟩
  rintro ⟨a,b⟩
  have key : (Fintype.card B : k) • c (a,b) + R (a,b) v = v := by
    simp only [v,map_sum,Nat.cast_smul_eq_nsmul]
    rw [← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun t => ?_
    rw [← coc]
    have h := coc (1,b*t) (a,1)
    simpa [zero] using h
  have f : (Fintype.card B : k) • c (a,b) = v - R (a,b) v := eq_sub_of_add_eq key
  rw [map_neg, map_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← smul_sub, ← f,
    inv_smul_smul₀ nz]

/-- If cocycles restricted to the first factor are coboundaries, so
are all cocycles on the direct product. -/
theorem product_vanishing (R : A × B →* Module.End k V)
    (nz : (Fintype.card B : k) ≠ 0)
    (vanish : ∀ f : A → V, (∀ a b, f (a*b) = f a + R (a,1) (f b)) →
      ∃ x, ∀ a, f a = R (a,1) x - x)
    (c : A × B → V) (coc : ∀ g h, c (g*h) = c g + R g (c h)) :
    ∃ x, ∀ g, c g = R g x - x := by
  obtain ⟨x,hx⟩ := vanish (fun a => c (a,1))
    (fun a b => by simpa using coc (a,1) (b,1))
  let d (g : A × B) := c g - (R g x - x)
  have dh (g h) : d (g*h) = d g + R g (d h) := by
    simp only [d,coc,map_mul,Module.End.mul_apply,map_sub]
    abel
  obtain ⟨y,hy⟩ := average R nz d dh (fun a => sub_eq_zero.mpr (hx a))
  refine ⟨x+y,fun g => ?_⟩
  have e : c g - (R g x - x) = R g y - y := hy g
  rw [sub_eq_iff_eq_add] at e
  rw [e,map_add]
  abel

end QV.Coprime
