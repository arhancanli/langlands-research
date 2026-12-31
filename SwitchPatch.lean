import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Switch

variable {A B : Type} [CommRing A] [CommRing B] {r s : ℕ}

/-- The exponent for lifting relations through a forgetful map whose
kernel consists of ghosts. The forgetful map need not be surjective. -/
theorem pull_pow (f : A →+* B) {I : Ideal B} (hI : I ^ r = ⊥) :
    Ideal.comap f I ^ r ≤ RingHom.ker f := by
  change _ ≤ Ideal.comap f (⊥ : Ideal B)
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, ← hI]
  exact pow_le_pow_left' Ideal.map_comap_le r

theorem forget_exponent (f : A →+* B) {I : Ideal B} (hI : I ^ r = ⊥)
    (hg : RingHom.ker f ^ s = ⊥) :
    (Ideal.comap f I) ^ (r*s) = ⊥ := by
  rw [pow_mul]
  exact bot_unique ((pow_le_pow_left' (pull_pow f hI) s).trans hg.le)

variable {ι : Type} {D : ι → Type} [∀ i, CommRing (D i)]

/-- Componentwise nilpotence with the same exponent survives passage to a
subalgebra of a product, even with infinitely many components. -/
theorem common_exponent (f : ∀ i, A →+* D i) (I : ∀ i, Ideal (D i))
    (hf : ∀ x : A, (∀ i, f i x = 0) → x = 0)
    (hI : ∀ i, I i ^ r = ⊥) :
    (⨅ i, Ideal.comap (f i) (I i)) ^ r = ⊥ := by
  apply bot_unique
  intro x hx
  apply Ideal.mem_bot.mpr
  apply hf
  intro i
  apply RingHom.mem_ker.mp
  apply pull_pow (f i) (hI i)
  exact (pow_le_pow_left' (iInf_le (fun j => Ideal.comap (f j) (I j)) i) r) hx

theorem relation_patched (f : ∀ i, A →+* D i) (I : ∀ i, Ideal (D i))
    (hf : ∀ x : A, (∀ i, f i x = 0) → x = 0)
    (hI : ∀ i, I i ^ r = ⊥)
    (x y : A) (h : ∀ i, f i x - f i y ∈ I i) : (x-y)^r = 0 := by
  have hxy : x-y ∈ ⨅ i, Ideal.comap (f i) (I i) := by
    rw [Ideal.mem_iInf]
    intro i
    rw [Ideal.mem_comap, map_sub]
    apply h
  have hh := Ideal.pow_mem_pow hxy r
  rwa [common_exponent f I hf hI, Ideal.mem_bot] at hh

/-- No cancellation of denominators at a characteristic p point. -/
theorem horizontal_relation {L : Type} [Field L] (φ : A →+* L)
    {c x y : A} (hc : φ c ≠ 0) (h : (c*x-c*y)^r = 0) : φ x = φ y := by
  have he := congrArg φ h
  rw [map_pow, map_zero, map_sub, map_mul, map_mul] at he
  exact mul_left_cancel₀ hc (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he))

theorem marked_relation {L : Type} [Field L] (φ : A →+* L)
    (f : ∀ i, A →+* D i) (I : ∀ i, Ideal (D i))
    (hf : ∀ x : A, (∀ i, f i x = 0) → x = 0)
    (hI : ∀ i, I i ^ r = ⊥) {c x y : A}
    (hc : φ c ≠ 0) (h : ∀ i, f i c * f i x - f i c * f i y ∈ I i) :
    φ x = φ y := by
  apply horizontal_relation (r := r) φ hc
  exact relation_patched f I hf hI _ _ (by simpa only [map_mul] using h)

end QV.Switch
