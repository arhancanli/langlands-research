import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Linarith

/-! A single set of directions works for every small exponent.
Over the prime field the annihilator may be any additive subgroup. -/
noncomputable section
namespace QV.Nearby
open IntermediateField Module
variable {F k : Type*} [Field F] [Field k] [Algebra F k] [Fintype F] [Fintype k]

theorem card_bound (S : IntermediateField F k) [Fintype S] (hs : S ≠ ⊤) :
    Fintype.card F * Fintype.card S ≤ Fintype.card k := by
  have ht : S.toSubalgebra.toSubmodule ≠ ⊤ := by
    intro h
    apply hs
    apply top_unique
    intro x _
    show x ∈ S.toSubalgebra.toSubmodule
    rw [h]
    trivial
  have hdim : finrank F S < finrank F k := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [finrank_top] at h
    exact h
  rw [Module.card_eq_pow_finrank (K:=F) (V:=S),Module.card_eq_pow_finrank (K:=F) (V:=k),
      ← pow_succ']
  exact Nat.pow_le_pow_right (Fintype.card_pos) hdim

theorem large_order_generator {x : k} (hx : x ≠ 0)
    (ho : orderOf x = Fintype.card k - 1)
    {r : ℕ} (hr : 0 < r) (hl : r < Fintype.card F) :
    F⟮x^r⟯ = ⊤ := by
  let S := F⟮x^r⟯
  let : Fintype S := Fintype.ofFinite _
  let y : S := ⟨x^r,mem_adjoin_simple_self F _⟩
  have hy : y ≠ 0 := fun h => (pow_ne_zero r hx) (congrArg Subtype.val h)
  have hu := FiniteField.pow_card_sub_one_eq_one y hy
  have hh : x^(r*(Fintype.card S-1))=1 := by
    rw [pow_mul]
    exact congrArg (fun z : S => (z:k)) hu
  have hs : 1 < Fintype.card S := Fintype.one_lt_card
  have h := Nat.le_of_dvd (Nat.mul_pos hr (Nat.sub_pos_of_lt hs)) (orderOf_dvd_of_pow_eq_one hh)
  rw [ho] at h
  by_contra hn
  have hc := card_bound S hn
  have := Nat.mul_le_mul_right (Fintype.card S) (Nat.succ_le_of_lt hl)
  rw [Nat.mul_sub, mul_one] at h
  rw [Nat.succ_mul] at this
  omega

theorem common_basis {x : k} (hx : x ≠ 0)
    (ho : orderOf x = Fintype.card k - 1)
    {r : ℕ} (hr : 0 < r) (hl : r < Fintype.card F) :
    ∃ B : PowerBasis F k, B.dim=finrank F k ∧
      ∀ i : Fin B.dim, B.basis i = (x^i.val)^r := by
  let B := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R:=F) (x^r))
    (large_order_generator hx ho hr hl)
  refine ⟨B,B.finrank.symm,fun i => ?_⟩
  rw [B.basis_eq_pow,show B.gen=x^r from PowerBasis.ofAdjoinSimpleEqTop_gen _ _,
      ← pow_mul, mul_comm r i.val,pow_mul]

theorem common_span {x : k} (hx : x ≠ 0)
    (ho : orderOf x = Fintype.card k - 1)
    {r : ℕ} (hr : 0 < r) (hl : r < Fintype.card F)
    (S : Submodule F k) (hs : ∀ i : ℕ, i < finrank F k → (x^i)^r ∈ S) :
    S = ⊤ := by
  obtain ⟨B,hb,h⟩ := common_basis hx ho hr hl
  apply top_unique
  intro y _
  rw [← B.basis.sum_repr y]
  exact S.sum_mem fun i _ => S.smul_mem _ (by rw [h]; exact hs _ (hb ▸ i.isLt))

end QV.Nearby
