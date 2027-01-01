import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

noncomputable section
namespace QV.Dyadic

open PowerSeries IsLocalRing
open scoped PowerSeries

variable {A : Type*} [CommRing A]

/-- A varying second factor is allowed on the right. -/
def correction (u : A) (w : A⟦X⟧) : A⟦X⟧ :=
  C u * (1 + X) - w ^ 2

theorem correction_linear (u : A) (w : A⟦X⟧) :
    coeff 1 (correction u w) = u - 2 * (coeff 1 w * constantCoeff w) := by
  simp [correction, pow_two, coeff_one_mul, coeff_C_mul, two_mul]

variable [IsLocalRing A]

theorem corrected_order (u : A) (w : A⟦X⟧)
    (two : residue A 2 = 0) (unit : residue A u ≠ 0)
    (compat : residue A u = residue A (constantCoeff w) ^ 2) :
    ((correction u w).map (residue A)).order = ↑(1 : ℕ) := by
  rw [order_eq_nat]
  constructor
  · rw [coeff_map, correction_linear, map_sub, map_mul, two, zero_mul, sub_zero]
    exact unit
  · intro i hi
    have : i = 0 := Nat.lt_one_iff.mp hi
    rw [this, coeff_map]
    rw [coeff_zero_eq_constantCoeff]
    simp [correction, compat]

variable [IsAdicComplete (maximalIdeal A) A]

/-- The literal inclusion of constants becomes a bijection after imposing
one order-one equation. No smoothness or domain hypothesis on A. -/
theorem constants_bijective (g : A⟦X⟧)
    (ord : (g.map (residue A)).order = ↑(1 : ℕ)) :
    Function.Bijective (fun a : A => Ideal.Quotient.mk (Ideal.span {g}) (C a)) := by
  have nz : g.map (residue A) ≠ 0 := by
    intro h
    rw [h, order_zero] at ord
    simp at ord
  have len : (g.map (Ideal.Quotient.mk (maximalIdeal A))).order.toNat = 1 := by
    change (g.map (residue A)).order.toNat = 1
    rw [ord]
    rfl
  constructor
  · intro a b h
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
    have div : IsWeierstrassDivision 0 g (-q) (Polynomial.C (a-b)) := by
      constructor
      · rw [len]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
      · rw [Polynomial.coe_C, map_sub, hq, mul_neg, neg_add_cancel]
    have eq := (IsWeierstrassDivision.eq_zero nz div).2
    exact sub_eq_zero.mp (Polynomial.C_injective (by simpa using eq))
  · intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,r,h⟩ := exists_isWeierstrassDivision f nz
    have deg := h.degree_lt
    rw [len] at deg
    have eq : r = Polynomial.C (r.coeff 0) := by
      apply Polynomial.eq_C_of_degree_le_zero
      cases hr : r.degree with
      | bot => exact bot_le
      | coe n =>
        rw [hr] at deg
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp deg))
    refine ⟨r.coeff 0, Eq.symm (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨q,?_⟩))⟩
    rw [← Polynomial.coe_C, ← eq, h.eq_mul_add, add_sub_cancel_right]

theorem eliminate_determinant (u : A) (w : A⟦X⟧)
    (two : residue A 2 = 0) (unit : residue A u ≠ 0)
    (compat : residue A u = residue A (constantCoeff w) ^ 2) :
    Function.Bijective (fun a : A =>
      Ideal.Quotient.mk (Ideal.span {correction u w}) (C a)) :=
  constants_bijective _ (corrected_order u w two unit compat)

end QV.Dyadic
