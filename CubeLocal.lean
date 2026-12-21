import CubeIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Residue field criterion and the size of the dual stationary blocks. -/
noncomputable section
open scoped Classical
namespace QV.Cube
universe u
variable {A : Type u} [CommRing A] {P : Ideal A} {r : ℕ}

theorem lift_units (hr : 2 ≤ r) [P.IsMaximal] :
    ∃ (k : Type u) (_ : Field k) (f : (A ⧸ P^r) →+* k),
      ∀ a, f a ≠ 0 → IsUnit a := by
  let _ := Ideal.Quotient.field P
  have hl : P^r ≤ P := Ideal.pow_le_self (by omega)
  let f := Ideal.Quotient.factor hl
  refine ⟨A ⧸ P,inferInstance,f,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.Quotient.factor_surjective hl (f x)⁻¹
  have hc : f (x*y-1)=0 := by
    change f y = _ at hy
    rw [map_sub,map_mul,hy,mul_inv_cancel₀ hx,map_one,sub_self]
  have hn : IsNilpotent (x*y-1) := by
    obtain ⟨a,he⟩ := Ideal.Quotient.mk_surjective (x*y-1)
    rw [← he] at hc ⊢
    have hh : a∈P := Ideal.Quotient.eq_zero_iff_mem.mp hc
    refine ⟨r,?_⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hh r
  apply isUnit_of_mul_isUnit_left (y:=y)
  simpa using hn.isUnit_one_add

theorem scalar_norm (κ : ℂ) (hκ : κ * star κ = 1) : ‖κ‖ = 1 := by
  have hh := congrArg norm hκ
  rw [norm_mul,norm_star,norm_one] at hh
  nlinarith [norm_nonneg κ]

theorem block_exponent {x : ℝ} (hx : 1 ≤ x) (hr : 2 ≤ r) :
    x^(r-r/2) ≤ (x^r)^((2:ℝ)/3) := by
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ x),
      ← Real.rpow_natCast x (r-r/2)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have he : (r-r/2)*3 ≤ r*2 := by omega
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<3)]
  exact_mod_cast he

variable [IsDedekindDomain A] [Infinite A] [Fintype (A ⧸ P^r)]

theorem block_norm (hr : 2 ≤ r) [Fintype (part (P^r) (P^(r/2)))] :
    (Fintype.card (part (P^r) (P^(r/2))) : ℝ) ≤
       (Ideal.absNorm (P^r) : ℝ)^((2:ℝ)/3) := by
  have he : P^(r-r/2) * P^(r/2) = P^r := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : r/2 ≤ r)]
  have hf : Finite (A ⧸ P) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective
        (Ideal.pow_le_self (I:=P) (n:=r) (by omega)))
  have hh : 1 ≤ Ideal.absNorm P := Nat.pos_of_ne_zero
    ((Ideal.absNorm_ne_zero_iff P).mpr hf)
  rw [part_count he,map_pow,map_pow,Nat.cast_pow,Nat.cast_pow]
  exact block_exponent (by exact_mod_cast hh) hr

end QV.Cube
