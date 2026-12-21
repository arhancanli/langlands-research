import CubeBound

/-! The annihilator factor equals the norm of the greatest common divisor. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R]

def killed (L : R) : Ideal R where
  carrier := {x | L*x=0}
  add_mem' := fun {x y} hx hy => (mul_add L x y).trans (by rw [show L*x=0 from hx,
    show L*y=0 from hy,zero_add])
  zero_mem' := mul_zero _
  smul_mem' := fun c x hx => show L*(c*x)=0 by rw [mul_left_comm,show L*x=0 from hx,mul_zero]

theorem dual_killed (L : R) : Dual (Ideal.span {L}) (killed L) := by
  intro x
  change _ ↔ L*x=0
  constructor
  · intro he
    rw [mul_comm]
    exact he L (Ideal.subset_span (Set.mem_singleton L))
  · intro he a ha
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [← mul_assoc,mul_comm x L,he,zero_mul]

variable [Fintype R]

theorem kill_quot {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) (L : R) :
    (kill L).card = Nat.card (R ⧸ Ideal.span {L}) := by
  let D : Ideal R := Ideal.span {L}
  let N := killed L
  let _ : Fintype N := Fintype.ofFinite _
  let _ : Fintype D := Fintype.ofFinite _
  have hh : Fintype.card N * Fintype.card D = Fintype.card R := by
    exact_mod_cast dual_card hp (dual_killed L)
  have hc := D.card_eq_card_quotient_mul_card
  change Nat.card R = Nat.card D * Nat.card (R ⧸ D) at hc
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α:=D)] at hc
  have he : Fintype.card N = Nat.card (R ⧸ D) :=
    mul_right_cancel₀ Fintype.card_pos.ne' (hh.trans (hc.trans (Nat.mul_comm _ _)))
  suffices (kill L).card = Fintype.card N from this.trans he
  rw [Fintype.card_subtype]
  rfl

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]
    {U : Ideal A} [Fintype (A ⧸ U)]

theorem kill_norm {ψ : AddChar (A ⧸ U) ℂ} (hp : ψ.IsPrimitive) (x : A) :
    (kill (Ideal.Quotient.mk U x)).card = Ideal.absNorm (U ⊔ Ideal.span {x}) := by
  have hh := Nat.card_congr (DoubleQuot.quotQuotEquivQuotSup U (Ideal.span {x})).toEquiv
  rw [Ideal.map_span,Set.image_singleton] at hh
  rw [kill_quot hp]
  exact hh

theorem part_count {I J : Ideal A} (hu : J*I=U) [Fintype (part U I)] :
    Fintype.card (part U I) = Ideal.absNorm J := by
  have hi : U ≤ I := by rw [← hu]; exact Ideal.mul_le_right
  have hi' : Ideal.absNorm I ≠ 0 := by
    have hf := Finite.of_equiv ((A ⧸ U) ⧸ part U I)
      (DoubleQuot.quotQuotEquivQuotOfLE hi).toEquiv
    exact (Ideal.absNorm_ne_zero_iff I).mpr hf
  have hc := (part U I).card_eq_card_quotient_mul_card
  change Ideal.absNorm U = Nat.card (part U I) * Nat.card ((A ⧸ U) ⧸ part U I) at hc
  have he : Nat.card ((A ⧸ U) ⧸ part U I) = Ideal.absNorm I :=
    Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hi).toEquiv
  have hm : Ideal.absNorm U = Ideal.absNorm J * Ideal.absNorm I := by
    rw [← hu,map_mul]
  rw [he,hm,Nat.card_eq_fintype_card] at hc
  exact mul_right_cancel₀ hi' hc.symm

end QV.Cube
