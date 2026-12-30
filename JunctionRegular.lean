import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

noncomputable section
namespace QV.Junction

open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Division by the uniformizer preserves a predicate with no units.
    A local Krull intersection argument then kills the predicate. -/
theorem divide_to_zero (u : R) (hu : maximalIdeal R = Ideal.span {u})
    (P : R → Prop) (hm : ∀ y, P y → ¬IsUnit y)
    (hd : ∀ z, P (u*z) → P z) (y : R) (hy : P y) : y = 0 := by
  have hh (n : ℕ) : ∀ x, P x → x ∈ maximalIdeal R ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      have hm' : x ∈ maximalIdeal R := hm x hx
      have huu : u ∈ maximalIdeal R := by rw [hu]; exact Ideal.subset_span (by simp)
      rw [hu, Ideal.mem_span_singleton] at hm'
      obtain ⟨z, rfl⟩ := hm'
      rw [pow_succ']
      exact Ideal.mul_mem_mul huu (ih z (hd z hx))
  have h : y ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr (fun n => hh n y hy)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top'), Ideal.mem_bot] at h
  exact h

/-- A horizontal prime under a multiplicity-one special generic point
    is forced to be the zero ideal. -/
theorem no_second_branch (u : R) (hu : maximalIdeal R = Ideal.span {u})
    (P : Ideal R) [P.IsPrime] (hp : u ∉ P) : P = ⊥ := by
  apply bot_unique
  intro y hy
  exact divide_to_zero u hu (· ∈ P)
    (fun _ h => (show _ ∈ maximalIdeal R from le_maximalIdeal Ideal.IsPrime.ne_top' h))
    (fun _ h => (Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hp) y hy

theorem graph_domain (u : R) (hu : maximalIdeal R = Ideal.span {u})
    (hf : ∀ z, u * z = 0 → z = 0) : IsDomain R := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y hxy
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  apply divide_to_zero u hu (fun y => x*y = 0) _ _ y hxy
  · intro v hv hvu
    obtain ⟨w, rfl⟩ := hvu
    exact hx ((Units.mul_left_eq_zero w).mp hv)
  · intro z h
    apply hf
    rw [mul_left_comm]
    exact h

theorem graph_dvr (u : R) (hu : maximalIdeal R = Ideal.span {u})
    (hf : ∀ z, u * z = 0 → z = 0) :
    let _ := graph_domain u hu hf
    IsDiscreteValuationRing R := by
  intro hdomain
  have notField : ¬IsField R := by
    rw [isField_iff_maximalIdeal_eq, hu, Ideal.span_singleton_eq_bot]
    intro he
    exact one_ne_zero (hf 1 (by simp [he]))
  have hp : (maximalIdeal R).IsPrincipal := ⟨u, hu⟩
  exact ((IsDiscreteValuationRing.TFAE R notField).out 5 1).mp hp

end QV.Junction
