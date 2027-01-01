import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Support

noncomputable section
namespace QV.Lifting

open PrimeSpectrum

variable {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- Transport the closed support across an equivariant congruence. -/
theorem support_switch (I : Ideal R)
    (e : (M ⧸ (I • ⊤ : Submodule R M)) ≃ₗ[R] (N ⧸ (I • ⊤ : Submodule R N)))
    (x : PrimeSpectrum R) (hx : I ≤ x.asIdeal) :
    x ∈ Module.support R M ↔ x ∈ Module.support R N := by
  have eq := e.support_eq
  rw [Module.support_quotient, Module.support_quotient] at eq
  have h : x ∈ zeroLocus I := hx
  simpa only [Set.mem_inter_iff, h, and_true] using Set.ext_iff.mp eq x

/-- A one-way quotient of reductions suffices. A regular scalar ensures
that the component selected on the second module is horizontal. -/
theorem horizontal_switch (I : Ideal R)
    (f : (N ⧸ (I • ⊤ : Submodule R N)) →ₗ[R] (M ⧸ (I • ⊤ : Submodule R M)))
    (hf : Function.Surjective f) (x : PrimeSpectrum R) (hx : I ≤ x.asIdeal)
    (source : Module.annihilator R M ≤ x.asIdeal) (π : R) (reg : IsSMulRegular N π) :
    ∃ y ∈ (Module.annihilator R N).minimalPrimes, y ≤ x.asIdeal ∧ π ∉ y := by
  have sub := Module.support_subset_of_surjective f hf
  rw [Module.support_quotient, Module.support_quotient] at sub
  have hn : x ∈ Module.support R N :=
    (sub (a := x) ⟨Module.mem_support_iff_of_finite.mpr source, hx⟩).1
  obtain ⟨y,hy,le⟩ := Ideal.exists_minimalPrimes_le
    (Module.mem_support_iff_of_finite.mp hn)
  exact ⟨y,hy,le,reg.notMem_of_mem_minimalPrimes hy⟩

/-- The contracted prime need not itself be minimal. -/
theorem force_branch {A : Type*} [CommRing A] (g : A →+* R)
    {y x : Ideal R} [y.IsPrime] (hy : y ≤ x)
    (J P : Ideal A) (action : J ≤ y.comap g)
    (unique : ∀ Q ∈ J.minimalPrimes, Q ≤ x.comap g → Q = P) :
    P ≤ y.comap g := by
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_minimalPrimes_le action
  rw [← unique Q hQ (le_trans h (Ideal.comap_mono hy))]
  exact h

/-- A single point with the required projections forces the entire tuple
on one horizontal component, including every specialization of that component. -/
theorem simultaneous_switch {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (g : ∀ i, A i →+* R) (J P : ∀ i, Ideal (A i)) (I : Ideal R)
    (f : (N ⧸ (I • ⊤ : Submodule R N)) →ₗ[R] (M ⧸ (I • ⊤ : Submodule R M)))
    (hf : Function.Surjective f) (x : PrimeSpectrum R) (hx : I ≤ x.asIdeal)
    (source : Module.annihilator R M ≤ x.asIdeal) (π : R) (reg : IsSMulRegular N π)
    (action : ∀ i, J i ≤ (Module.annihilator R N).comap (g i))
    (unique : ∀ i Q, Q ∈ (J i).minimalPrimes → Q ≤ x.asIdeal.comap (g i) → Q = P i) :
    ∃ y ∈ (Module.annihilator R N).minimalPrimes, y ≤ x.asIdeal ∧ π ∉ y ∧
      ∀ z : Ideal R, y ≤ z → ∀ i, P i ≤ z.comap (g i) := by
  obtain ⟨y,hy,le,hπ⟩ := horizontal_switch I f hf x hx source π reg
  have : y.IsPrime := hy.1.1
  refine ⟨y,hy,le,hπ,fun z hz i => ?_⟩
  have ha := le_trans (action i) (Ideal.comap_mono hy.1.2)
  exact le_trans (force_branch (g i) le (J i) (P i) ha (unique i)) (Ideal.comap_mono hz)

end QV.Lifting
