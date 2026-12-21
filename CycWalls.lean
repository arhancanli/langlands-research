import CycPrincipal
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Pole products for ordered chambers. Every wall carrying a pole has
the same orientation in a reference order. The reverse order therefore
attains all of the poles at once. -/
noncomputable section
namespace QV.Cyclic
open Finset

variable {R F E D B : Type*} [CommRing R] [Field F] [Algebra R F]

def walls (s : Finset E) (a b : E → B) (o : B → ℤ) : Finset E :=
  s.filter fun e => o (b e) < o (a e)

theorem reverse_walls (s : Finset E) (a b : E → B) (v : B → ℤ)
    (hv : ∀ e ∈ s, v (a e) < v (b e)) :
    walls s a b (-v) = s := by
  apply filter_true_of_mem
  intro e he
  exact neg_lt_neg (hv e he)

theorem extend_pole (s t : Finset E) (ht : t ⊆ s) (d : E → R)
    (v : R) (x : F) (h : algebraMap R F (∏ e ∈ t, d e) * x = algebraMap R F v) :
    ∃ w : R, algebraMap R F w = algebraMap R F (∏ e ∈ s, d e) * x := by
  classical
  refine ⟨(∏ e ∈ s \ t, d e) * v, ?_⟩
  rw [← prod_sdiff ht, map_mul, map_mul, mul_assoc, h]

/-- Identify the full quotient from the one-wall identities with their
regular unit factors, without choosing a basis of the specialized module. -/
theorem reversed_chamber [IsDomain R] [IsFractionRing R F]
    (s : Finset E) (a b : E → B) (o : D → B → ℤ) (v : B → ℤ)
    (hv : ∀ e ∈ s, v (a e) < v (b e))
    (rev : D) (hr : o rev = -v)
    (d : E → R) (hd : ∀ e ∈ s, d e ≠ 0) (g : D → F)
    (pole : ∀ i, ∃ w : R, IsUnit w ∧
      algebraMap R F (∏ e ∈ walls s a b (o i), d e) * g i = algebraMap R F w)
    (m : Ideal R) :
    let J := Submodule.span R (Set.range g)
    Nonempty ((J ⧸ (m • (⊤ : Submodule R J))) ≃ₗ[R] (R ⧸ m)) := by
  have hd' : algebraMap R F (∏ e ∈ s, d e) ≠ 0 := by
    intro h
    exact (prod_ne_zero_iff.mpr hd) (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  apply chamber_quotient g _ hd' _ _ m
  · intro i
    obtain ⟨w, _, he⟩ := pole i
    exact extend_pole s _ (filter_subset _ _) d w (g i) he
  · obtain ⟨w, hu, he⟩ := pole rev
    rw [hr, reverse_walls s a b v hv] at he
    exact ⟨rev, w, hu, he.symm⟩

end QV.Cyclic
