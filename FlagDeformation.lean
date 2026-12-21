import FlagPrimary

/-! Finite extensions on the Koszul page, and a bound for the power of the
specialized polynomial required to exclude a primary component. -/

noncomputable section
namespace QV.FlagTrace
open Polynomial Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- For a filtration on the abutment, the next subquotient may require
a different annihilator. -/
theorem filtered_product (T : End K V) (F : ℕ → Submodule K V) (p : ℕ → K[X])
    (hz : F 0 = ⊥) (n : ℕ)
    (step : ∀ j < n, ∀ x ∈ F (j + 1), aeval T (p j) x ∈ F j)
    (x : V) (hx : x ∈ F n) :
    aeval T (∏ j ∈ Finset.range n, p j) x = 0 := by
  induction n generalizing x with
  | zero =>
    have h : x = 0 := by simpa [hz] using hx
    simp [h]
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, End.mul_apply]
    exact ih (fun j hj => step j (Nat.lt_succ_of_lt hj)) _
      (step n (Nat.lt_succ_self n) x hx)

theorem filtered_annihilator (T : End K V) (F : ℕ → Submodule K V) (p : K[X])
    (hz : F 0 = ⊥) (n : ℕ) (ht : F n = ⊤)
    (step : ∀ j < n, ∀ x ∈ F (j + 1), aeval T p x ∈ F j) :
    aeval T (p ^ n) = 0 := by
  ext x
  have hx : x ∈ F n := by simp [ht]
  simpa using filtered_product T F (fun _ => p) hz n step x hx

/-- Uniformly for the full primary part. The length n controls the
annihilator, independently of the order j of the input generalized eigenvector. -/
theorem filtered_vanish (S : End K U) (T : End K V) (u : K)
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : ∀ x, f (S x) = T (f x))
    (N : Submodule K U) (hN : ∀ x ∈ N, S x ∈ N) (hg : ∀ x ∈ N, g (f x) = 0)
    (hinj : Function.Injective (T - u • (1 : End K V)))
    (F : ℕ → Submodule K V) (p : K[X]) (hp : p ≠ 0)
    (hz : F 0 = ⊥) (n : ℕ) (ht : F n = ⊤)
    (step : ∀ i < n, ∀ z ∈ F (i + 1), aeval T p z ∈ F i)
    (j : ℕ) (x : U) (hx : ((S - u • (1 : End K U)) ^ j) x ∈ N) :
    g (f x) = 0 :=
  vanish_primary S T u f g hf N hN hg hinj _ (pow_ne_zero n hp)
    (filtered_annihilator T F p hz n ht step) j x hx

/-- An endomorphism with image on every level in the next smaller level
of a separated descending filtration vanishes on all fixed vectors. -/
theorem separated_fixed (A : End K V) (F : ℕ → Submodule K V)
    (h : (⨅ i, F i) = ⊥) (h0 : F 0 = ⊤)
    (step : ∀ i, ∀ x ∈ F i, A x ∈ F (i+1)) (x : V) (hx : A x = x) : x = 0 := by
  rw [← Submodule.mem_bot K, ← h, Submodule.mem_iInf]
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => simpa only [hx] using step n x ih

end QV.FlagTrace
