import CompPositive
import CompBrauer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.FixedPoints

noncomputable section
namespace QV.Companions

open Finset MulAction

variable {G X J I K : Type} [Group G] [MulAction G X]

def fixEquiv (X : Type) [MulAction G X] (y g : G) :
    fixedBy X g ≃ fixedBy X (y*g*y⁻¹) where
  toFun x := ⟨y • x.val, by
    have h : g • x.val = x.val := x.property
    change (y*g*y⁻¹) • (y • x.val) = y • x.val
    rw [mul_smul, inv_smul_smul, mul_smul, h]⟩
  invFun x := ⟨y⁻¹ • x.val, by
    have h : (y*g*y⁻¹) • x.val = x.val := x.property
    change g • (y⁻¹ • x.val) = y⁻¹ • x.val
    rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h
    exact h⟩
  left_inv x := Subtype.ext (inv_smul_smul y x.val)
  right_inv x := Subtype.ext (smul_inv_smul y x.val)

variable [Fintype G] [∀ g : G, Fintype (fixedBy X g)]
  [Fintype (Quotient (orbitRel G X))] [Field K]

theorem fixed_sum (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))] :
    (∑ g : G, (Fintype.card (fixedBy X g) : K)) =
      (Fintype.card G : K) * Fintype.card (Quotient (orbitRel G X)) := by
  rw [← Nat.cast_sum, sum_card_fixedBy_eq_card_orbits_mul_card_group,
      Nat.cast_mul, mul_comm]

variable [CharZero K] [Fintype J] [Fintype I]

/-- With the Frobenius reciprocity formula for the squared norm and a
multiplicity-free restriction, the Brauer pairing counts the orbits. -/
theorem norm_counts_orbits (X : Type) [MulAction G X]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (a : I → ℤ) (b : J → K) (f : J → G → K)
    (h : ∀ g, (1 : K) = ∑ j, b j * inducedValue (f j) g)
    (hf : ((∑ i, a i * a i : ℤ) : K) =
      ∑ j, b j * ∑ g, f j g * (Fintype.card (fixedBy X g) : K)) :
    ∑ i, a i * a i = (Fintype.card (Quotient (orbitRel G X)) : ℤ) := by
  apply Int.cast_injective (α := K)
  rw [hf, Int.cast_natCast]
  apply global_norm b f h (fun g => (Fintype.card (fixedBy X g) : K))
      _ _ (fun _ => rfl) _ (fixed_sum G X)
  intro y g
  exact congrArg Nat.cast (Fintype.card_congr (fixEquiv X y g).symm)

/-- Combined positivity criterion for a finite group acting on the
constituents of the restriction to a normal subgroup. -/
theorem honest_descent (a : I → ℤ) (m : I → Quotient (orbitRel G X) → ℕ)
    (b : J → K) (f : J → G → K)
    (h : ∀ g, (1 : K) = ∑ j, b j * inducedValue (f j) g)
    (hf : ((∑ i, a i * a i : ℤ) : K) =
      ∑ j, b j * ∑ g, f j g * (Fintype.card (fixedBy X g) : K))
    (hone : ∀ i x y, 0 < m i x → 0 < m i y → x = y)
    (htop : ∀ x, 0 < ∑ i, a i * (m i x : ℤ)) :
    ∀ i, a i = 0 ∨ a i = 1 :=
  signed_descent a m hone htop (norm_counts_orbits X a b f h hf)

end QV.Companions
