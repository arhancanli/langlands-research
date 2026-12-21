import CubeOrth
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! The stationary phase formula for every square ideal in a Dedekind domain. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {A : Type*} [CommRing A] [IsDedekindDomain A] (J : Ideal A)

def middle : Ideal (A ⧸ (J*J)) := J.map (Ideal.Quotient.mk (J*J))

omit [IsDedekindDomain A] in
theorem midnull : Null (middle J) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    Ideal.Quotient.mk_surjective).mp ha
  obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    Ideal.Quotient.mk_surjective).mp hb
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hx hy)

theorem midmax (hj : J ≠ 0) : MaxNull (middle J) := by
  intro x hx
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices hz : z ∈ J from Ideal.mem_map_of_mem _ hz
  apply (Ideal.span_singleton_le_iff_mem J).mp
  rw [← Ideal.dvd_iff_le, ← mul_dvd_mul_iff_right hj, Ideal.dvd_iff_le,
    Ideal.span_singleton_mul_le_iff]
  intro y hy
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact hx _ (Ideal.mem_map_of_mem _ hy)

variable [Infinite A]
theorem midcard [Finite (A ⧸ J)] :
    Nat.card (middle J) = Ideal.absNorm J := by
  have hj : Ideal.absNorm J ≠ 0 := (Ideal.absNorm_ne_zero_iff J).mpr inferInstance
  have he := (middle J).card_eq_card_quotient_mul_card
  have ho : Nat.card ((A ⧸ J*J) ⧸ middle J) = Ideal.absNorm J := by
    exact Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE
      (show J*J ≤ J from Ideal.mul_le_left)).toEquiv
  change Ideal.absNorm (J*J) = Nat.card (middle J) * Nat.card ((A ⧸ J*J) ⧸ middle J) at he
  rw [map_mul,ho] at he
  exact mul_right_cancel₀ hj he.symm

theorem abs_card [Fintype (A ⧸ J*J)] :
    (Fintype.card (A ⧸ J*J) : ℂ) = (Ideal.absNorm J : ℂ)^2 := by
  have hh : Fintype.card (A ⧸ J*J) = Ideal.absNorm (J*J) := Nat.card_eq_fintype_card.symm
  rw [hh,map_mul,sq,Nat.cast_mul]

theorem square_formula [Finite (A ⧸ J)] [Fintype (A ⧸ J*J)]
    {ψ : AddChar (A ⧸ J*J) ℂ} (hp : ψ.IsPrimitive) (h3 : IsUnit (3 : A ⧸ J*J))
    (hj : J ≠ 0) (z : (A ⧸ J*J)ˣ) :
    complete ψ z / (Fintype.card (A ⧸ J*J) : ℂ) =
      ∑ t : (A ⧸ J*J)ˣ, (if t^3=z then ψ (3*t.val) else 0) := by
  let _ : Fintype (middle J) := Fintype.ofFinite _
  have hd : (↑h3.unit⁻¹ : A ⧸ J*J)*3=1 := by
    calc
      _ = (↑h3.unit⁻¹ : A ⧸ J*J) * ↑h3.unit := by rw [h3.unit_spec]
      _ = 1 := by simp
  have hc : Fintype.card (middle J) = Ideal.absNorm J :=
    Nat.card_eq_fintype_card.symm.trans (midcard J)
  have hn : (Ideal.absNorm J : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Ideal.absNorm_ne_zero_iff J).mpr inferInstance)
  rw [even_conductor hp (midnull J) (midmax J hj) hd,abs_card,hc]
  field_simp

end QV.Cube
