import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace QV.Paired
open IsLocalRing

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [IsLocalRing R] [IsLocalRing A] [IsLocalRing B]

/-- The submodule used to form the relative cotangent space. -/
def higher (i : R →+* A) := (maximalIdeal A)^2 ⊔ (maximalIdeal R).map i

theorem higher_le (i : R →+* A) [IsLocalHom i] : higher i ≤ maximalIdeal A :=
  sup_le (Ideal.pow_le_self (by decide)) (map_maximalIdeal_le i)

theorem higher_map (i : R →+* A) (f : A →+* B) (hf : Function.Surjective f) :
    (higher i).map f = higher (f.comp i) := by
  rw [higher, Ideal.map_sup, Ideal.map_pow, map_maximalIdeal_of_surjective f hf,
    Ideal.map_map, higher]

/-- Correct the image of a chosen generator exactly, without changing
its class in the relative cotangent space. -/
theorem exact_image (i : R →+* A) [IsLocalHom i] (f : A →+* B)
    (hf : Function.Surjective f) (x : A) (hx : x ∈ maximalIdeal A) (y : B)
    (h : f x - y ∈ higher (f.comp i)) :
    ∃ z ∈ maximalIdeal A, f z = y ∧ x - z ∈ higher i := by
  rw [← higher_map i f hf, Ideal.mem_map_iff_of_surjective f hf] at h
  obtain ⟨d,hd,eq⟩ := h
  exact ⟨x-d, (maximalIdeal A).sub_mem hx (higher_le i hd),
    by rw [map_sub,eq,sub_sub_cancel], by rwa [sub_sub_cancel]⟩

end QV.Paired
