import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations

/-! Detection of the selected arithmetic components. A finite module with
one faithful vector has a nonzero quotient at every proper ideal. -/
noncomputable section
namespace QV.Cyclic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem faithful_quotient [Module.Finite R M]
    (v : M) (hv : ∀ a : R, a • v = 0 → a = 0)
    (I : Ideal R) (hi : I ≠ ⊤) :
    I • (⊤ : Submodule R M) ≠ ⊤ := by
  intro h
  obtain ⟨r, hr, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule R M) Module.Finite.fg_top h.ge
  have e := hv r (hz v Submodule.mem_top)
  apply hi
  apply (Ideal.eq_top_iff_one I).mpr
  simpa [e] using I.neg_mem hr

theorem trivial_action_avoids_radical (e : R) (he : ∀ x : M, e • x = x)
    (I : Ideal R) (hi : I • (⊤ : Submodule R M) ≠ ⊤) :
    e ∉ I.radical := by
  rintro ⟨n, hn⟩
  have hp (x : M) : (e^n) • x = x := by
    clear hn
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, he, ih]
  apply hi
  apply top_unique
  intro x hx
  rw [← hp x]
  exact Submodule.smul_mem_smul hn hx

/-- Each closed point is isolated set-theoretically in a test fiber
having nonzero module quotient. This suffices even over nonreduced rings. -/
theorem selected_components (e : R) (idem : e * e = e)
    (he : ∀ x : M, e • x = x)
    (seen : ∀ m : Ideal R, m.IsMaximal →
      ∃ I : Ideal R, m ≤ I.radical ∧ I • (⊤ : Submodule R M) ≠ ⊤) : e = 1 := by
  have hu : IsUnit e := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨I, hI, hq⟩ := seen m hm
    exact trivial_action_avoids_radical e he I hq
      (hI (hm' (Ideal.mem_span_singleton_self e)))
  exact hu.mul_left_cancel (idem.trans (mul_one e).symm)

end QV.Cyclic
