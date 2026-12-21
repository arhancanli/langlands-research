import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Normalized torsion and the persistence of the central-zero table. -/
namespace QV.Quaternion
variable {K : Type*} [Field K] [CharZero K]

theorem integer_trace {z : K} {n : ℕ} (hn : 0 < n) (hz : z^n=1)
    (a b : ℤ) (hb : b ≠ 0) (he : b * (z + z⁻¹) = (a : K)) : b ∣ a := by
  have h₁ : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
  have h₂ : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow,hz,inv_one]; exact isIntegral_one)
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hi : IsIntegral ℤ ((a : ℚ) / b) := by
    apply (isIntegral_ratCast_iff (K := K)).mp
    have hb' : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast, ← he, mul_div_cancel_left₀ _ hb']
    exact h₁.add h₂
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨c, ?_⟩
  have hc' : (c : ℚ) * b = a := (eq_div_iff (Int.cast_ne_zero.mpr hb)).mp hc
  rw [mul_comm] at hc'
  exact_mod_cast hc'.symm

theorem no_torsion {z : K} (a b : ℤ) (hb : b ≠ 0) (hn : ¬ b ∣ a)
    (he : b * (z + z⁻¹) = (a : K)) (n : ℕ) (h : 0 < n) :
    z^n ≠ 1 ∧ z^n ≠ -1 := by
  constructor
  · exact fun hz => hn (integer_trace h hz a b hb he)
  · intro hz
    apply hn
    apply integer_trace (Nat.mul_pos h (by decide : 0 < 2)) _ a b hb he
    rw [pow_mul,hz]
    simp

theorem no_square_torsion {z : K} (a b : ℤ) (hb : b ≠ 0) (hn : ¬ b ∣ a)
    (he : b * (z^2 + (z^2)⁻¹) = (a : K)) (n : ℕ) (h : 0 < n) :
    z^n ≠ 1 ∧ z^n ≠ -1 := by
  have hx := (no_torsion a b hb hn he n h).1
  rw [← pow_mul,mul_comm,pow_mul] at hx
  exact ⟨fun hz => hx (by simp [hz]), fun hz => hx (by simp [hz])⟩

omit [CharZero K] in
theorem square_expression (p a h z : K) (h₁ : 4*h = 8*p^2+a^2) :
    4*(z^4 - a*z^3 + h*z^2 - p^2*a*z+p^4) = (2*z^2-a*z+2*p^2)^2 := by
  linear_combination z^2*h₁

omit [CharZero K] in
theorem maximal_expression (p z : K) :
    z^4-4*p*z^3+6*p^2*z^2-p^2*(4*p)*z+p^4 = (z-p)^4 := by ring

theorem nonmaximal_row {p a h : ℤ} (hp : p ≠ 0) (ha : ¬ 2*p ∣ a)
    (hh : 4*h=8*p^2+a^2) {z : K} (hz : z ≠ 0)
    (he : ((p : K)*z)^4 - a*(p*z)^3 + h*(p*z)^2 - (p:K)^2*a*(p*z)+(p:K)^4 = 0)
    (n : ℕ) (hn : 0 < n) : z^n ≠ 1 ∧ z^n ≠ -1 := by
  have hpK : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hs := square_expression (p : K) a h (p*z) (by exact_mod_cast hh)
  rw [he,mul_zero,eq_comm] at hs
  have hr := eq_zero_of_pow_eq_zero hs
  apply no_torsion a (2*p) (mul_ne_zero (by decide) hp) ha _ n hn
  push_cast
  field_simp
  apply mul_left_cancel₀ hpK
  linear_combination hr

theorem zero_row {p h : ℤ} (hp : p ≠ 0) (hh : ¬ p^2 ∣ h) {z : K} (hz : z ≠ 0)
    (he : ((p : K)*z)^4 + h*(p*z)^2 + (p:K)^4 = 0)
    (n : ℕ) (hn : 0 < n) : z^n ≠ 1 ∧ z^n ≠ -1 := by
  have hpK : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp
  apply no_square_torsion (-h) (p^2) (pow_ne_zero 2 hp) (by simpa using hh) _ n hn
  push_cast
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hpK)
  linear_combination he

end QV.Quaternion
