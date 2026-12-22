import UrEigen
import UrJet

/-! The support of a filtered quotient, an explicit pole bound, and the
criterion for a nonzero eigenfunctional with zero vacuum coefficient. -/
namespace QV.Unramified
variable {K R M : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M]

def inLayer (y : R →ₐ[K] K) (N P : Submodule R M) : Prop :=
  ∀ a : R, (∀ x ∈ P, a • x ∈ N) → y a = 0

theorem split_support (y : R →ₐ[K] K) (N P T : Submodule R M)
    (hn : N ≤ P) (hp : P ≤ T) :
    inLayer y N T ↔ inLayer y N P ∨ inLayer y P T := by
  constructor
  · intro h
    by_contra! hf
    obtain ⟨a, ha, hya⟩ : ∃ a : R, (∀ x ∈ P, a • x ∈ N) ∧ y a ≠ 0 := by
      simpa [inLayer] using hf.1
    obtain ⟨b, hb, hyb⟩ : ∃ b : R, (∀ x ∈ T, b • x ∈ P) ∧ y b ≠ 0 := by
      simpa [inLayer] using hf.2
    have hz := h (a*b) fun x hx => by rw [mul_smul]; exact ha _ (hb _ hx)
    rw [map_mul] at hz
    exact mul_ne_zero hya hyb hz
  · rintro (h|h) a ha
    · exact h a fun x hx => ha x (hp hx)
    · exact h a fun x hx => hn (ha x hx)

theorem support_layers (y : R →ₐ[K] K) (F : ℕ → Submodule R M)
    (h : Monotone F) (n : ℕ) :
    inLayer y (F 0) (F n) ↔ ∃ i < n, inLayer y (F i) (F (i+1)) := by
  induction n with
  | zero =>
    refine iff_of_false (fun hs => ?_) (by simp)
    exact one_ne_zero ((map_one y).symm.trans (hs 1 fun x hx => by simpa using hx))
  | succ n ih =>
    rw [split_support _ _ (F n) _ (h (Nat.zero_le _)) (h (Nat.le_succ n)), ih]
    constructor
    · rintro (⟨i, hi, he⟩|he)
      · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨n, Nat.lt_succ_self n, he⟩
    · rintro ⟨i, hi, he⟩
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt|rfl
      · exact Or.inl ⟨i, hlt, he⟩
      · exact Or.inr he

theorem denominator_power (F : ℕ → Submodule R M) (I : Ideal R)
    (h : ∀ i, I • F (i+1) ≤ F i) (n : ℕ) :
    I ^ n • F n ≤ F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Submodule.mul_smul]
    exact (smul_mono_right _ (h n)).trans ih

theorem denominator_clears (F : ℕ → Submodule R M) (I : Ideal R)
    (h : ∀ i, I • F (i+1) ≤ F i) (n : ℕ) (hn : F n = ⊤)
    (v : M) (hv : ∀ x ∈ F 0, ∃ a : R, x = a • v) (d : R) (hd : d ∈ I^n) :
    clears d v := by
  intro x
  have hx : x ∈ F n := by rw [hn]; exact Submodule.mem_top
  exact hv _ ((denominator_power F I h n) (Submodule.smul_mem_smul hd hx))

variable [Module K M] [IsScalarTower K R M] [Module.Finite R M]

theorem invisible_iff (y : R →ₐ[K] K) (F : ℕ → Submodule R M)
    (h : Monotone F) (n : ℕ) (hn : F n = ⊤)
    (v : M) (hzero : ∀ x, x ∈ F 0 ↔ ∃ a : R, x = a • v) :
    (∃ f : M →ₗ[K] K, eigen y f ∧ f ≠ 0 ∧ f v = 0) ↔
      ∃ i < n, inLayer y (F i) (F (i+1)) := by
  rw [← support_layers y F h n, hn]
  have hu : inLayer y (F 0) ⊤ ↔ supported y (F 0) := by simp [inLayer, supported]
  rw [hu, support_iff_dual]
  constructor
  · rintro ⟨f, hf, hnz, he⟩
    refine ⟨f, hf, hnz, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := (hzero x).mp hx
    rw [hf a v, he, mul_zero]
  · rintro ⟨f, hf, hnz, he⟩
    exact ⟨f, hf, hnz, he v ((hzero v).mpr ⟨1, (one_smul R v).symm⟩)⟩

end QV.Unramified
