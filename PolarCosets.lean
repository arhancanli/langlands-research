import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Defs

noncomputable section
namespace QV.Polar

open Finset
variable {I R K : Type*} [CommRing R] [IsDomain R] [Field K]

/-- A filtration on functions in a coordinate ring. Only products are needed. -/
structure Degree (R : Type*) [CommRing R] where
  le : ℕ → Set R
  one : (1 : R) ∈ le 0
  mul : ∀ i j, ∀ f ∈ le i, ∀ g ∈ le j, f * g ∈ le (i+j)

omit [IsDomain R] in
theorem product_degree (D : Degree R) (s : Finset I) (f : I → R) {m : ℕ}
    (h : ∀ i, f i ∈ D.le m) :
    (∏ i ∈ s, f i) ∈ D.le (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.one
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact D.mul _ _ _ (h i) _ ih

variable {G : Type*} [Group G]
/-- Passage from bounded-degree detection on a group to a subgroup
covered by finitely many translates. Translation acts on the left. -/
theorem coset_detection (D : Degree R) (ev : G → R →+* K) (U : Subgroup G)
    (s : Finset I) (g : I → G)
    (cover : ∀ x : G, ∃ i ∈ s, ((g i)⁻¹ * x) ∈ U)
    (tr : G → R ≃+* R) (m : ℕ)
    (bound : ∀ x, ∀ f ∈ D.le m, tr x f ∈ D.le m)
    (eval : ∀ x y f, ev x (tr y f) = ev (y⁻¹ * x) f)
    (detect : ∀ f ∈ D.le (s.card * m), (∀ x, ev x f = 0) → f = 0)
    {f : R} (hf : f ∈ D.le m) (hu : ∀ x ∈ U, ev x f = 0) : f = 0 := by
  classical
  let a := fun i => tr (g i) f
  have hp := product_degree D s a (fun i => bound (g i) f hf)
  have hz : ∏ i ∈ s, a i = 0 := by
    refine detect _ hp fun x => ?_
    rw [map_prod]
    obtain ⟨i,hi,hx⟩ := cover x
    apply prod_eq_zero hi
    exact (eval x (g i) f).trans (hu _ hx)
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hz
  exact (map_eq_zero_iff _ (tr (g i)).injective).mp hi

end QV.Polar
