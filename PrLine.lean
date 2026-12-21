import Mathlib.LinearAlgebra.Span.Basic

/-! A split summand of a free line after localization, and the removal
of a common annihilator from a finite filtration. -/
noncomputable section
namespace QV.Principal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem projection_on_ring [IsDomain R] (p : R →ₗ[R] R)
    (hi : ∀ x, p (p x) = p x) (x : R) (hx : p x ≠ 0) :
    ∀ y, p y = y := by
  have he (z : R) : p z = z * p 1 := by
    simpa only [smul_eq_mul, mul_one] using p.map_smul z (1 : R)
  have hp : p 1 = 1 := by
    apply mul_left_cancel₀ hx
    rw [← he (p x), hi, mul_one]
  intro y
  rw [he, hp, mul_one]

theorem projection_on_line [IsDomain R] (e : M ≃ₗ[R] R) (p : M →ₗ[R] M)
    (hi : ∀ x, p (p x) = p x) (x : M) (hx : p x ≠ 0) :
    ∀ y, p y = y := by
  let q := e.toLinearMap.comp (p.comp e.symm.toLinearMap)
  have eq (y : R) : q y = e (p (e.symm y)) := rfl
  have hq (z : R) : q (q z) = q z := by
    simp only [eq, LinearEquiv.symm_apply_apply, hi]
  have hu : q (e x) ≠ 0 := by simpa [eq] using hx
  intro y
  have h := projection_on_ring q hq (e x) hu (e y)
  simpa [eq] using h

/-- Injectivity on the successive layers implies injectivity on the
whole filtered space. -/
theorem filtration_torsion (D : R) (F : ℕ → Submodule R M)
    (zero : F 0 = ⊥) (n : ℕ) (top : F n = ⊤)
    (layers : ∀ i < n, ∀ x ∈ F (i+1), D • x ∈ F i → x ∈ F i)
    (x : M) (h : D • x = 0) : x = 0 := by
  have he (i : ℕ) (hi : i ≤ n) (hx : x ∈ F i) : x = 0 := by
    induction i with
    | zero => simpa [zero] using hx
    | succ i ih =>
      exact ih (Nat.le_of_succ_le hi) (layers i hi x hx (by rw [h]; exact (F i).zero_mem))
  exact he n le_rfl (by simp [top])

theorem lift_equality (D : R) (p : M →ₗ[R] M) (hinj : ∀ x : M, D • x = 0 → x = 0)
    (hlocal : ∀ x, ∃ n : ℕ, (D ^ n) • (p x - x) = 0) : ∀ x, p x = x := by
  intro x
  obtain ⟨n, hn⟩ := hlocal x
  apply sub_eq_zero.mp
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ', mul_smul] at hn
    exact ih (hinj _ hn)

end QV.Principal
