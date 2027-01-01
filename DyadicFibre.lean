import DyadicVariable

noncomputable section
namespace QV.Dyadic

open PowerSeries IsLocalRing
open scoped PowerSeries

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    {B : Type*} [CommRing B]

/-- Changing the other coordinates arbitrarily gives exactly one point
of the corrected quotient. The square term can depend on every coordinate. -/
theorem extend_point (u : A) (w : A⟦X⟧)
    (two : residue A 2 = 0) (unit : residue A u ≠ 0)
    (compat : residue A u = residue A (constantCoeff w) ^ 2)
    (φ : A →+* B) :
    ∃! ψ : A⟦X⟧ ⧸ Ideal.span {correction u w} →+* B,
      ∀ a : A, ψ (Ideal.Quotient.mk _ (C a)) = φ a := by
  let I := Ideal.span {correction u w}
  let e : A ≃+* A⟦X⟧ ⧸ I := RingEquiv.ofBijective ((Ideal.Quotient.mk I).comp C)
    (eliminate_determinant u w two unit compat)
  refine ⟨φ.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a
    change φ (e.symm (e a)) = φ a
    rw [e.symm_apply_apply]
  · intro ψ hψ
    apply RingHom.ext
    intro y
    obtain ⟨a,rfl⟩ := e.surjective y
    change ψ (e a) = φ (e.symm (e a))
    rw [e.symm_apply_apply]
    exact hψ a

omit [IsAdicComplete (maximalIdeal A) A] [IsLocalRing A] in
theorem relation_at_point (u : A) (w : A⟦X⟧)
    (ψ : A⟦X⟧ ⧸ Ideal.span {correction u w} →+* B) :
    ψ (Ideal.Quotient.mk _ (C u)) * (1 + ψ (Ideal.Quotient.mk _ X)) =
      ψ (Ideal.Quotient.mk _ w) ^ 2 := by
  have h : Ideal.Quotient.mk (Ideal.span {correction u w}) (correction u w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let f := ψ.comp (Ideal.Quotient.mk (Ideal.span {correction u w}))
  have hf : f (C u * (1 + X) - w^2) = 0 := (congrArg ψ h).trans (map_zero ψ)
  rw [map_sub, map_mul, map_add, map_one, map_pow, sub_eq_zero] at hf
  exact hf

end QV.Dyadic
