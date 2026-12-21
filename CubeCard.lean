import CubeOrth

/-! Finite dual-ideal cardinality and the polar equations of the form. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] {I J : Ideal R}

theorem polar_test (h3 : IsUnit (3:R)) (a b : R) :
    2*a+b ∈ J ∧ a+2*b ∈ J ↔ a∈J ∧ b∈J := by
  have div (x:R) (hx : 3*x ∈ J) : x ∈ J := by
    have hh := J.mul_mem_left (↑h3.unit⁻¹ : R) hx
    have ht : (↑h3.unit⁻¹ : R)*3=1 := by
      exact h3.unit.inv_mul
    rwa [← mul_assoc,ht,one_mul] at hh
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply div
      rw [show 3*a = 2*(2*a+b)-(a+2*b) by ring]
      exact J.sub_mem (J.mul_mem_left _ ha) hb
    · apply div
      rw [show 3*b = 2*(a+2*b)-(2*a+b) by ring]
      exact J.sub_mem (J.mul_mem_left _ hb) ha
  · rintro ⟨ha,hb⟩
    exact ⟨J.add_mem (J.mul_mem_left _ ha) hb,J.add_mem ha (J.mul_mem_left _ hb)⟩

variable [Fintype I] [Fintype J]

theorem subideal_count (h : J ≤ I) (c : ℂ) :
    (∑ x : I, if x.val ∈ J then c else 0) = Fintype.card J * c := by
  symm
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply Fintype.sum_of_injective (fun u : J => (⟨u.val,h u.property⟩ : I))
  · exact fun _ _ he => Subtype.ext (congrArg (fun a : I => a.val) he)
  · intro i hi
    exact ite_eq_right (fun he => hi ⟨⟨i.val,he⟩,rfl⟩)
  · exact fun u => (ite_eq_left u.property).symm

variable [Fintype R]

theorem ideal_count (J : Ideal R) [Fintype J] (c : ℂ) :
    (∑ x : R, if x ∈ J then c else 0) = Fintype.card J * c := by
  symm
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    exact ite_eq_right (fun he => hi ⟨⟨i,he⟩,rfl⟩)
  · exact fun u => (ite_eq_left u.property).symm

theorem dual_card {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) (ha : Dual I J) :
    (Fintype.card J : ℂ) * (Fintype.card I : ℂ) = Fintype.card R := by
  rw [← ideal_count]
  simp_rw [← sum_orth hp ha]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ hp]
  simp

end QV.Cube
