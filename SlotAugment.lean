import SlotSupport
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section
namespace QV.Lifting

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N]

/-- Scalar regularity on the module forces each support component to
dominate the scalar ring. Integrality then supplies every fibre. -/
theorem every_fibre [Algebra.IsIntegral S R]
    (reg : ∀ s : S, s ≠ 0 → IsSMulRegular N (algebraMap S R s))
    (y : Ideal R) (hy : y ∈ (Module.annihilator R N).minimalPrimes)
    (a : Ideal S) [a.IsPrime] :
    ∃ z ≥ y, z.IsPrime ∧ z.under S = a := by
  have : y.IsPrime := hy.1.1
  apply Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
  intro s hs
  by_cases h : s = 0
  · exact h.symm ▸ a.zero_mem
  · exact False.elim ((reg s h).notMem_of_mem_minimalPrimes hy hs)

variable [Module.Finite R N]

/-- Over a common integral image, force all local branches after augmentation.
No hypothesis on minimality of contractions or component dimensions is used. -/
theorem switch_at_augmentation [Algebra.IsIntegral S R]
    {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (g : ∀ i, A i →+* R) (J P : ∀ i, Ideal (A i)) (I : Ideal R)
    (f : (N ⧸ (I • ⊤ : Submodule R N)) →ₗ[R] (M ⧸ (I • ⊤ : Submodule R M)))
    (hf : Function.Surjective f) (x : PrimeSpectrum R) (hx : I ≤ x.asIdeal)
    (source : Module.annihilator R M ≤ x.asIdeal)
    (reg : ∀ s : S, s ≠ 0 → IsSMulRegular N (algebraMap S R s))
    (action : ∀ i, J i ≤ (Module.annihilator R N).comap (g i))
    (unique : ∀ i Q, Q ∈ (J i).minimalPrimes → Q ≤ x.asIdeal.comap (g i) → Q = P i)
    (a : Ideal S) [a.IsPrime] :
    ∃ z : PrimeSpectrum R, z ∈ Module.support R N ∧ z.asIdeal.under S = a ∧
      ∀ i, P i ≤ z.asIdeal.comap (g i) := by
  have hone : IsSMulRegular N (1 : R) := by intro u v h; simpa using h
  obtain ⟨y,hy,_,_,labels⟩ := simultaneous_switch g J P I f hf x hx source
    1 hone action unique
  obtain ⟨z,hz,hp,ha⟩ := every_fibre reg y hy a
  exact ⟨⟨z,hp⟩,Module.mem_support_iff_of_finite.mpr (le_trans hy.1.2 hz),ha,labels z hz⟩

end QV.Lifting
