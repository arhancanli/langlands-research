import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! A faithful algebra on a finite module and its specializations.
The algebra B need not commute, and the finite base module M need not be free. -/
noncomputable section
open Polynomial Finset LinearMap
namespace QV.TypeA

variable {R B M V : Type*} [CommRing R] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup V] [Module B V]
  {ρ : B →ₐ[R] Module.End R M} {m : Ideal R}

theorem end_polynomial_lift {b : B} (hρ : Function.Injective ρ)
    (hb : range (ρ b) ≤ m • (⊤ : Submodule R M)) :
    ∃ p : R[X], p.Monic ∧ (∀ i < p.natDegree, p.coeff i ∈ m) ∧
       aeval b p = 0 := by
  obtain ⟨p,hp,_,hc,he⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R (ρ b) m hb
  refine ⟨p,hp,fun i hi => Ideal.pow_le_self (Nat.sub_pos_of_lt hi).ne' (hc i), hρ ?_⟩
  rw [map_zero, ← Polynomial.aeval_algHom_apply, he]

theorem scalar_polynomial {p : R[X]} {b : B}
    (hm : ∀ a ∈ m, ∀ v : V, algebraMap R B a • v = 0)
    (hp : p.Monic) (hc : ∀ i < p.natDegree, p.coeff i ∈ m) (v : V) :
    aeval b p • v = (b ^ p.natDegree) • v := by
  rw [aeval_eq_sum_range, sum_range_succ, add_smul, sum_smul]
  have hzero : (∑ i ∈ Finset.range p.natDegree, (p.coeff i • b ^ i) • v) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [Algebra.smul_def, mul_smul, hm _ (hc i (mem_range.mp hi))]
  rw [hzero,zero_add,hp.coeff_natDegree,one_smul]

theorem specialization_nilpotent {b : B} (hρ : Function.Injective ρ)
    (hm : ∀ a ∈ m, ∀ v : V, algebraMap R B a • v = 0)
    (hb : range (ρ b) ≤ m • (⊤ : Submodule R M)) :
    ∃ n : ℕ, ∀ v : V, (b ^ n) • v = 0 := by
  obtain ⟨p,hp,hc,he⟩ := end_polynomial_lift hρ hb
  exact ⟨p.natDegree,fun v => by rw [← scalar_polynomial hm hp hc, he, zero_smul]⟩

theorem specialization_fixed_zero {b : B} {v : V} (hρ : Function.Injective ρ)
    (hm : ∀ a ∈ m, ∀ w : V, algebraMap R B a • w = 0)
    (hb : range (ρ b) ≤ m • (⊤ : Submodule R M))
    (hv : b • v = v) : v = 0 := by
  obtain ⟨n,hn⟩ := specialization_nilpotent hρ hm hb
  have hi : ∀ k : ℕ, (b ^ k) • v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_smul,hv,ih]
  exact (hi n).symm.trans (hn v)

theorem specialization_kernel [IsSimpleModule B V]
    {b : B} (hρ : Function.Injective ρ)
    (hm : ∀ a ∈ m, ∀ w : V, algebraMap R B a • w = 0)
    (hb : range (ρ b) ≤ m • (⊤ : Submodule R M)) (v : V) :
    b • v = 0 := by
  by_contra h
  obtain ⟨c,hc⟩ := IsSimpleModule.toSpanSingleton_surjective B h v
  have hb' : range (ρ (b*c)) ≤ m • (⊤ : Submodule R M) := by
    rw [map_mul]
    rintro _ ⟨x,rfl⟩
    exact hb ⟨ρ c x,rfl⟩
  apply h
  apply specialization_fixed_zero hρ hm hb'
  change c • (b • v) = v at hc
  rw [mul_smul,hc]

end QV.TypeA
