import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Passing through a trace fiber when only the first map intertwines a line
operator. No endomorphism of the final target or dimension bound is used. -/
noncomputable section
namespace QV.FlagTrace
open Polynomial Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem through_polynomial (S : End K U) (T : End K V) (f : U →ₗ[K] V)
    (hf : ∀ x, f (S x) = T (f x)) (p : K[X]) (x : U) :
    f (aeval S p x) = aeval T p (f x) := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a), mul_assoc,
      map_mul, map_mul (aeval T), aeval_X, aeval_X,
      End.mul_apply, End.mul_apply, hf, ih]

theorem invariant_polynomial (S : End K U) (N : Submodule K U)
    (hN : ∀ x ∈ N, S x ∈ N) (p : K[X]) {x : U} (hx : x ∈ N) :
    aeval S p x ∈ N := by
  induction p using Polynomial.induction_on with
  | C a => simpa [Algebra.algebraMap_eq_smul_one] using N.smul_mem a hx
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a), mul_assoc,
      map_mul, aeval_X, End.mul_apply]
    exact hN _ ih

theorem cancel_injective_power (A B : End K V) (hA : Function.Injective A)
    (n : ℕ) (h : A ^ n * B = 0) : B = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    ext x
    apply hA
    rw [← End.mul_apply, h, LinearMap.zero_apply, map_zero]

theorem remove_root (T : End K V) (u : K)
    (hinj : Function.Injective (T - u • (1 : End K V)))
    (p : K[X]) (hp : p ≠ 0) (h : aeval T p = 0) :
    ∃ b : K[X], IsCoprime (X - C u) b ∧ aeval T b = 0 := by
  obtain ⟨b, he, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp u
  refine ⟨b, (irreducible_X_sub_C u).coprime_iff_not_dvd.mpr hn, ?_⟩
  rw [he, map_mul, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one] at h
  exact cancel_injective_power _ _ hinj _ h

/-- A generalized eigenvector modulo N goes to zero, even if f does not
descend to the quotient and g is arbitrary outside f(N). -/
theorem vanish_primary (S : End K U) (T : End K V) (u : K)
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hf : ∀ x, f (S x) = T (f x))
    (N : Submodule K U) (hN : ∀ x ∈ N, S x ∈ N) (hg : ∀ x ∈ N, g (f x) = 0)
    (hinj : Function.Injective (T - u • (1 : End K V)))
    (p : K[X]) (hp : p ≠ 0) (h : aeval T p = 0)
    (j : ℕ) (x : U) (hx : ((S - u • (1 : End K U)) ^ j) x ∈ N) :
    g (f x) = 0 := by
  obtain ⟨b, hc, hb⟩ := remove_root T u hinj p hp h
  obtain ⟨r, s, hrs⟩ := (hc.pow_left : IsCoprime ((X - C u) ^ j) b)
  have e := LinearMap.congr_fun (congrArg (aeval S) hrs) x
  rw [map_add, map_one, LinearMap.add_apply, End.one_apply,
    map_mul, map_mul (aeval S) s, End.mul_apply, End.mul_apply,
    map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at e
  rw [← e, map_add, map_add, hg _ (invariant_polynomial S N hN r hx),
    through_polynomial S T f hf s, through_polynomial S T f hf b,
    hb, LinearMap.zero_apply, map_zero, map_zero, add_zero]

end QV.FlagTrace
