import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Equalize

open Finset

variable {k : Type*} [Field k] {I J : Type*} [Fintype J]

/-- The row difference of two permitted monomial multiplicities. -/
theorem row_probe (u v t : J → k) (i : J)
    (away : ∀ j, j ≠ i → u j = v j) :
    (∑ j, u j * t j) - ∑ j, v j * t j = (u i - v i) * t i := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · exact (sub_mul _ _ _).symm
  · intro j _ hj
    rw [away j hj, sub_self]
  · simp

theorem row_separates (u v t : J → k) (i : J)
    (away : ∀ j, j ≠ i → u j = v j) (diff : u i ≠ v i)
    (left : ∑ j, u j * t j = 0) (right : ∑ j, v j * t j = 0) :
    t i = 0 := by
  have h := row_probe u v t i away
  rw [left,right,sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr diff)

theorem rank_one_probes (Y : I → I → k)
    (d : ∀ i, Y i i = 0)
    (o : ∀ i j, i ≠ j → Y i i + Y i j = 0) : ∀ i j, Y i j = 0 := by
  intro i j
  classical
  by_cases e : i = j
  · subst j
    exact d i
  · simpa [d] using o i j e

def cycleTest (Y : I → I → J → J → k) (p : J → J)
    (z : J → k) (i i' : I) : k := ∑ j, z j * Y i i' j (p j)

/-- A transitive collection of positions and two probes differing
only at a specified row detect every matrix coefficient, in arbitrary
characteristic and without dividing by the rank. -/
theorem tensor_probes (Y : I → I → J → J → k)
    (A : (J → J) → (J → k) → Prop)
    (rich : ∀ j j', ∃ p u v, A p u ∧ A p v ∧ p j = j' ∧
      (∀ r, r ≠ j → u r = v r) ∧ u j ≠ v j)
    (diag : ∀ p z, A p z → ∀ i, cycleTest Y p z i i = 0)
    (off : ∀ p z, A p z → ∀ i i', i ≠ i' →
        cycleTest Y p z i i + cycleTest Y p z i i' = 0) :
    ∀ i i' j j', Y i i' j j' = 0 := by
  intro i i' j j'
  obtain ⟨p,u,v,hu,hv,hp,away,diff⟩ := rich j j'
  rw [← hp]
  apply row_separates u v (fun r => Y i i' r (p r)) j away diff
  · exact rank_one_probes (cycleTest Y p u) (diag p u hu) (off p u hu) i i'
  · exact rank_one_probes (cycleTest Y p v) (diag p v hv) (off p v hv) i i'

omit [Fintype J] in
theorem tensor_spectrum (a : I → k) (b : J → k)
    (units : ∀ i, a i ≠ 0) (simple : Function.Injective b)
    (avoid : ∀ i i', i ≠ i' → ∀ j j', a i * b j ≠ a i' * b j') :
    Function.Injective (fun u : I × J => a u.1 * b u.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i = i' := by
    by_contra ne
    exact avoid i i' ne j j' h
  subst i'
  have hj : j = j' := simple (mul_left_cancel₀ (units i) h)
  subst j'
  rfl

end QV.Equalize
