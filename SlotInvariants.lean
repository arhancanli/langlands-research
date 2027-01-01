import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace QV.Lifting

open MulAction

variable {p : ℕ} {G : Type*} [Group G]
theorem card_dvd (k V : Type*) [Field k] [Fintype k] [CharP k p]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] :
    p ∣ Nat.card V := by
  obtain ⟨m,_,hm⟩ := FiniteField.card k p
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_eq_fintype_card, hm, ← pow_mul]
  exact dvd_pow_self _ (Nat.mul_pos m.2 (Module.finrank_pos (R := k) (M := V))).ne'

variable [Fact p.Prime]

theorem fixed_nonzero (k : Type*) [Field k] [Fintype k] [CharP k p]
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] [Finite V] [DistribMulAction G V] (h : IsPGroup p G) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v := by
  have h0 : (0 : V) ∈ fixedPoints G V := mem_fixedPoints.mpr (fun g => smul_zero g)
  obtain ⟨v,hv,hneq⟩ :=
    h.exists_fixed_point_of_prime_dvd_card_of_fixed_point V (card_dvd (p := p) k V) h0
  exact ⟨v,Ne.symm hneq, mem_fixedPoints.mp hv⟩

/-- Pass a nonzero equivariant functional to the new coefficient space
using a fixed vector, without semisimplifying the coefficients. -/
theorem change_coefficient {k : Type*} [Field k] [Fintype k] [CharP k p]
    {P : Type*} [AddCommGroup P] [Module k P] [MulAction G P]
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] [Finite V] [DistribMulAction G V] [SMulCommClass G k V]
    (h : IsPGroup p G) (f : P →ₗ[k] k) (hf : f ≠ 0)
    (inv : ∀ g : G, ∀ x, f (g • x) = f x) :
    ∃ F : P →ₗ[k] V, F ≠ 0 ∧ ∀ g : G, ∀ x, F (g • x) = g • F x := by
  obtain ⟨v,hv,fix⟩ := fixed_nonzero k V h
  refine ⟨f.smulRight v, ?_, ?_⟩
  · intro e
    apply hf
    ext x
    have h0 : f x • v = 0 := LinearMap.congr_fun e x
    exact (smul_eq_zero.mp h0).resolve_right hv
  · intro g x
    simp only [LinearMap.smulRight_apply, inv, smul_comm g, fix]

end QV.Lifting
