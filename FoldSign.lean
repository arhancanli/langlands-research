import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace QV.Equalize

open Finset

theorem anticyclotomic_pair {A C : Type*} [CommGroup A] [CommGroup C]
    (f g : A →* C) (u u' : A) (conj : g u' = (f u')⁻¹) :
    f u * g u' = f (u / u') := by
  rw [map_div, div_eq_mul_inv, conj]

theorem sign_choices {A : Type*} [CommGroup A]
    (z : A) (N : ℕ) (hz : z ^ N = 1) (xs : Finset ℕ) (a : ℕ → A)
    (h : ∀ i ∈ xs, (a i) ^ N = 1) :
    ∃! t : A, t^N = 1 ∧ z * (∏ i ∈ xs, a i) * t = 1 := by
  let c := z * (∏ i ∈ xs, a i)
  refine ⟨c⁻¹, ⟨?_, mul_inv_cancel c⟩, ?_⟩
  · unfold c
    rw [inv_pow, mul_pow, hz, ← prod_pow, prod_eq_one h, mul_one, inv_one]
  · intro t ht
    exact mul_left_cancel (ht.2.trans (mul_inv_cancel c).symm)

theorem relation_detected {R : Type*} [CommRing R] (u : R)
    (nz : u ≠ 0) (p s : ℕ) [Fact p.Prime] [CharP R p]
    (big : 2 ≤ p^s) (sq : u^2 = 0) :
    (1+u)^(p^s) = 1 ∧ 1+u-1 ≠ 0 := by
  constructor
  · have hn : u^(p^s) = 0 := pow_eq_zero_of_le big sq
    rw [← iterateFrobenius_def, map_add, map_one, iterateFrobenius_def, hn, add_zero]
  · simpa using nz

theorem compatible_dimension (D g t : ℕ) :
    1 + t + D + g - (g + D + t) = 1 := by omega

end QV.Equalize
