import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Basic

noncomputable section
namespace QV.Sextic

variable {I G : Type*} [CommGroup G]

/-- If the old eigenvalues have distinct p-th powers,
the old and new unitarity permutations agree. -/
theorem same_permutation (p : ℕ) (r z : I → G) (σ τ : Equiv.Perm I)
    (hpow : Function.Injective fun i => (r i)^p) (ht : ∀ i, (z i)^p = 1)
    (hu : ∀ i, z (τ i) * r (τ i) = z i * r (σ i)) :
    τ = σ := by
  ext i
  have h := congrArg (fun t => t^p) (hu i)
  apply hpow
  simpa [mul_pow, ht] using h

theorem preserve_twist (p : ℕ) (r z : I → G) (σ τ : Equiv.Perm I)
    (hpow : Function.Injective fun i => (r i)^p) (ht : ∀ i, (z i)^p = 1)
    (hu : ∀ i, z (τ i) * r (τ i) = z i * r (σ i)) :
    ∀ i, z (σ i) = z i := by
  rw [same_permutation p r z σ τ hpow ht hu] at hu
  exact fun i => mul_right_cancel (hu i)

theorem common_block (p : ℕ) (r z : I → G) (c : G →* G) (σ τ : Equiv.Perm I)
    (hpow : Function.Injective fun i => (r i)^p) (ht : ∀ i, (z i)^p = 1)
    (hc : ∀ i, c (z i) = z i)
    (ho : ∀ i, r (σ i) = c (r i))
    (hn : ∀ i, z (τ i) * r (τ i) = c (z i * r i)) :
    ∀ i, z (σ i) = z i :=
  preserve_twist p r z σ τ hpow ht (fun i => by rw [hn, map_mul, hc, ho])

omit [CommGroup G] in
/-- On each block, the logarithm of the absolute value of the
determinant vanishes. -/
theorem block_modulus [Fintype I] [DecidableEq G]
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (z : I → G) (σ : Equiv.Perm I)
    (hs : ∀ i, z (σ i) = z i) (f : I → K) (hf : ∀ i, f (σ i) = -f i) (g : G) :
    (∑ i, if z i = g then f i else 0) = 0 := by
  let w := fun i => if z i = g then f i else 0
  have h : (∑ i, w i) = -(∑ i, w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv σ.symm w (fun i => -w i) (fun i => by
      obtain ⟨j,rfl⟩ := σ.surjective i
      by_cases h : z j = g <;> simp [w, hs, hf, h])
  change (∑ i, w i) = 0
  linarith


end QV.Sextic
