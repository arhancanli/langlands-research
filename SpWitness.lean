import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A dimension bound for simultaneous linear equations. -/
namespace QV.Spectrum
open Module
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem subspace_test (F : ι → Submodule K V) (U : Submodule K V) :
    ∃ s : Finset ι, s.card ≤ finrank K U ∧
      ∀ x ∈ U, (∀ i ∈ s, x ∈ F i) → ∀ i, x ∈ F i := by
  classical
  suffices G : ∀ n, ∀ T : Submodule K V, finrank K T ≤ n →
      ∃ s : Finset ι, s.card ≤ n ∧
      ∀ x ∈ T, (∀ i ∈ s, x ∈ F i) → ∀ i, x ∈ F i from G _ U le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT
    by_cases h : ∀ i, T ≤ F i
    · exact ⟨∅, Nat.zero_le _, fun _ hx _ i => h i hx⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    have lt : T ⊓ F i < T := lt_of_le_of_ne inf_le_left fun e =>
      hi (le_inf_iff.mp e.ge).2
    have hdim := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt lt) hT
    obtain ⟨s, hs, test⟩ := ih _ hdim _ le_rfl
    refine ⟨insert i s, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ hs).trans hdim)
    · intro x hx proof
      exact test x ⟨hx, proof i (Finset.mem_insert_self _ _)⟩ fun j hj =>
        proof j (Finset.mem_insert_of_mem hj)

theorem linear_test (F : ι → V →ₗ[K] V) (a : ι → K) :
    ∃ s : Finset ι, s.card ≤ finrank K V ∧
      ∀ x, (∀ i ∈ s, F i x = a i • x) ↔ ∀ i, F i x = a i • x := by
  let T := fun i => F i - a i • (LinearMap.id : V →ₗ[K] V)
  obtain ⟨s, hs, h⟩ := subspace_test (fun i => LinearMap.ker (T i)) ⊤
  refine ⟨s, by simpa using hs, fun x => ⟨?_, fun e i _ => e i⟩⟩
  simpa only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] using h x Submodule.mem_top

end QV.Spectrum
