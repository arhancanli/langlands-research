import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Nakayama

noncomputable section
namespace QV.Weights

open LinearMap
variable {R M N L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- Exactness up to the image of the last arrow is enough. -/
theorem length_to_image (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hi : Function.Injective f) (he : Function.Exact f g) :
    Module.length R M = Module.length R L + Module.length R (range g) := by
  apply Module.length_eq_add_of_exact f g.rangeRestrict hi g.surjective_rangeRestrict
  rw [exact_iff, ker_rangeRestrict]
  exact exact_iff.mp he

/-- In the five term sequence K → V → V → C → D both copies
    of the vertical module have finite length. -/
theorem vertical_cancellation (i : L →ₗ[R] M) (f : M →ₗ[R] M) (g : M →ₗ[R] N)
    (hv : Module.length R M ≠ ⊤)
    (hi : Function.Injective i) (h₁ : Function.Exact i f) (h₂ : Function.Exact f g) :
    Module.length R L = Module.length R (range g) := by
  have h := length_to_image i f hi h₁
  have h' := length_to_image (range f).subtype g (Submodule.subtype_injective _)
    (by rw [exact_iff, Submodule.range_subtype, exact_iff.mp h₂])
  have hfin : Module.length R (range f) ≠ ⊤ := by
    intro ht
    rw [ht, add_top] at h
    exact hv h
  rw [add_comm] at h
  exact WithTop.add_left_cancel hfin (h.symm.trans h')

def reductionMap (f : M →ₗ[R] M) (T : Submodule R M) :
    T →ₗ[R] (M ⧸ range f) := (range f).mkQ.comp T.subtype

/-- Saturation prevents extra kernel when reducing the torsion submodule. -/
theorem reduced_exact (f : M →ₗ[R] M) (T : Submodule R M)
    (hs : ∀ x, f x ∈ T ↔ x ∈ T) :
    Function.Exact (f.restrict (p := T) (q := T) (fun x hx => (hs x).mpr hx))
      (reductionMap f T) := by
  intro t
  change (range f).mkQ (t : M) = 0 ↔ _
  rw [← mem_ker, Submodule.ker_mkQ, mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, (hs x).mp (hx.symm ▸ t.property)⟩, Subtype.ext hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

theorem saturated_length (f : M →ₗ[R] M) (T : Submodule R M)
    (hs : ∀ x, f x ∈ T ↔ x ∈ T) (ht : Module.length R T ≠ ⊤) :
    Module.length R (ker f) = Module.length R (range (reductionMap f T)) := by
  have hk : ker f ≤ T := by
    intro x hx
    rw [← hs, mem_ker.mp hx]
    exact T.zero_mem
  apply vertical_cancellation (Submodule.inclusion hk) _ _ ht
    (Submodule.inclusion_injective hk) _ (reduced_exact f T hs)
  intro x
  constructor
  · intro hx
    exact ⟨⟨x, mem_ker.mpr (congrArg Subtype.val hx)⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (mem_ker.mp x.property)

theorem horizontal_length (f : M →ₗ[R] M) (T : Submodule R M)
    (hs : ∀ x, f x ∈ T ↔ x ∈ T) (ht : Module.length R T ≠ ⊤) :
    Module.length R (M ⧸ range f) = Module.length R (ker f) +
      Module.length R ((M ⧸ range f) ⧸ range (reductionMap f T)) := by
  rw [saturated_length f T hs ht]
  exact Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)

/-- Nakayama detects a surviving horizontal quotient. -/
theorem reduced_surjective_iff [Module.Finite R M] (f : M →ₗ[R] M)
    (T : Submodule R M)
    (hf : range f ≤ (Ideal.jacobson (⊥ : Ideal R)) • (⊤ : Submodule R M)) :
    range (reductionMap f T) = ⊤ ↔ T = ⊤ := by
  constructor
  · intro h
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top le_rfl
    intro x _
    obtain ⟨t, ht⟩ := range_eq_top.mp h ((range f).mkQ x)
    change (range f).mkQ (t : M) = (range f).mkQ x at ht
    have hx : x - (t : M) ∈ range f := by
      apply (show (range f).mkQ.ker ≤ range f by rw [Submodule.ker_mkQ])
      rw [mem_ker, map_sub, ht, sub_self]
    exact Submodule.mem_sup.mpr ⟨t, t.property, x-t, hf hx, add_sub_cancel _ _⟩
  · rintro rfl
    apply range_eq_top.mpr
    intro y
    obtain ⟨x, hx⟩ := (range f).mkQ_surjective y
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

theorem horizontal_strict [Module.Finite R M] (f : M →ₗ[R] M) (T : Submodule R M)
    (hs : ∀ x, f x ∈ T ↔ x ∈ T) (ht : Module.length R T ≠ ⊤)
    (hf : range f ≤ (Ideal.jacobson (⊥ : Ideal R)) • (⊤ : Submodule R M))
    (hred : Module.length R (M ⧸ range f) ≠ ⊤) :
    Module.length R (ker f) < Module.length R (M ⧸ range f) ↔ T ≠ ⊤ := by
  obtain ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hred)
  rw [saturated_length f T hs ht, ne_eq, ← reduced_surjective_iff f T hf]
  constructor
  · intro h e
    rw [e, Module.length_top] at h
    exact lt_irrefl _ h
  · exact Submodule.length_lt

theorem scalar_in_radical {s : R} (hs : s ∈ Ideal.jacobson (⊥ : Ideal R))
    (f : M →ₗ[R] M) (hf : ∀ x, f x = s • x) :
    range f ≤ (Ideal.jacobson (⊥ : Ideal R)) • (⊤ : Submodule R M) := by
  rintro _ ⟨x, rfl⟩
  rw [hf]
  exact Submodule.smul_mem_smul hs Submodule.mem_top

end QV.Weights
