import StringsWeight
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace QV.Strings
open Finset

variable {R K : Type*} [CommMonoidWithZero R] [CommMonoidWithZero K]
  [Nontrivial K] [NoZeroDivisors K]

theorem last_factor (Q H F : R) (ht : F = Q * H^2) : Q * H ∣ F := by
  exact ⟨H, by rw [ht,pow_two,mul_assoc]⟩

theorem square_start (Q A H F : R) (ht : F = (Q*A^2)*H^2) : A * H ∣ F := by
  refine ⟨Q*A*H, ?_⟩
  rw [ht,pow_two,pow_two]
  ac_rfl

variable {ι : Type*} (W T : Finset ι) (F D : ι → R) (n : ι → ℕ)

/-- W indexes all positive weight spaces, T the terminal ones. An
evaluation at the witness point kills its interval factor of the
orbit determinant and misses all *other* fixed-vector factors. -/
theorem intervals_iff (le : T ⊆ W) (localDvd : ∀ i ∈ T, D i ∣ F i)
    (separate : ∀ i ∈ T, ∃ φ : R →*₀ K, φ (D i) = 0 ∧
      ∀ j ∈ W, j ≠ i → φ (F j) ≠ 0) :
    (∏ i ∈ T, D i) ∣ (∏ i ∈ W, (F i)^(n i)) ↔ ∀ i ∈ T, 0 < n i := by
  constructor
  · intro hd i hi
    obtain ⟨φ,hφ,hs⟩ := separate i hi
    obtain ⟨r,hr⟩ := (dvd_prod_of_mem D hi).trans hd
    have hz := congrArg φ hr
    rw [map_prod, map_mul, hφ, zero_mul] at hz
    by_contra hp
    refine (prod_ne_zero_iff.mpr ?_) hz
    intro j hj
    rw [map_pow]
    by_cases e : j = i
    · rw [e, Nat.eq_zero_of_not_pos hp, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hs j hj e)
  · intro hp
    refine (prod_dvd_prod_of_dvd D (fun i => (F i)^(n i)) ?_).trans
      (prod_dvd_prod_of_subset T W _ le)
    intro i hi
    exact (localDvd i hi).trans (dvd_pow_self _ (hp i hi).ne')

/-- Consolidates the determinant test and the consecutive-length condition.
The lower labels are indexed by I and may include repetitions at different lengths. -/
theorem consecutive {α : Type*} (I : Finset α) (d : α → ℕ)
    (h : ι → ℕ) (b : ι → α → ℕ)
    (le : T ⊆ W) (localDvd : ∀ i ∈ T, D i ∣ F i)
    (separate : ∀ i ∈ T, ∃ φ : R →*₀ K, φ (D i) = 0 ∧
      ∀ j ∈ W, j ≠ i → φ (F j) ≠ 0) :
    (∏ i ∈ T, D i) ∣ (∏ i ∈ W, (F i)^(exponent I d (b i) (h i))) ↔
      ∀ i ∈ T, ∃ j ∈ I, d j = h i ∧ 0 < b i j := by
  rw [intervals_iff W T F D _ le localDvd separate]
  simp only [exponent_pos]

end QV.Strings
