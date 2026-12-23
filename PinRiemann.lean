import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace QV.Principal

/- The free parameters transferred from the last to the first
weight in each Frobenius chain. -/
open Finset

def size (g i : ℕ) := (2*i-1)*(g-1)

theorem gain (g i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    size g j = size g i + 2*(j-i)*(g-1) := by
  unfold size
  rw [←Nat.add_mul]
  congr 1
  omega

theorem balance (g i j a b : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hb : 1 ≤ b) :
    (a+1) * size g i + (b * size g j - size g i) =
    a * size g i + b * size g j := by
  have hi' : size g i ≤ size g j := by rw [gain g i j hi hij];omega
  have hb' := Nat.mul_le_mul_right (size g j) hb
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem total_balance {ι : Type*} (S : Finset ι) (g : ℕ) (i j a b : ι → ℕ)
    (hi : ∀ x ∈ S, 1 ≤ i x) (hij : ∀ x ∈ S, i x ≤ j x)
    (hb : ∀ x ∈ S, 1 ≤ b x) :
    (∑ x ∈ S, ((a x+1) * size g (i x) + (b x * size g (j x) - size g (i x)))) =
    ∑ x ∈ S, (a x * size g (i x) + b x * size g (j x)) := by
  exact Finset.sum_congr rfl (fun x hx => balance g _ _ _ _ (hi x hx) (hij x hx) (hb x hx))

theorem total_excess {ι : Type*} (S : Finset ι) (g : ℕ) (i j : ι → ℕ)
    (hi : ∀ x ∈ S, 1 ≤ i x) (hij : ∀ x ∈ S, i x ≤ j x) :
    (∑ x ∈ S, size g (j x)) =
    (∑ x ∈ S, size g (i x)) + (2 * (∑ x ∈ S, (j x-i x))) * (g-1) := by
  rw [Finset.mul_sum, Finset.sum_mul,←Finset.sum_add_distrib]
  exact sum_congr rfl (fun x hx => gain g _ _ (hi x hx) (hij x hx))

end QV.Principal
