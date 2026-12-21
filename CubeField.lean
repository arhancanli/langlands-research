import CubeParseval

/-! At a prime the missing trivial Gauss sum supplies a positive correction. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [Field R]

theorem full_field (χ : MulChar R ℂ) : Full χ ↔ χ ≠ 1 := by
  rw [MulChar.ne_one_iff]
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := h 0 (by simp)
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩ t ht
    simp only [isUnit_iff_ne_zero,not_not] at ht
    exact ⟨b,by simp [ht],hb⟩

variable [Fintype R] {ψ : AddChar R ℂ}

theorem field_trivial (hp : ψ.IsPrimitive) : gauss ψ 1 = -1 := by
  have hs := AddChar.sum_mulShift (1:R) hp
  simp only [mul_one, one_ne_zero,ite_false,Nat.cast_zero] at hs
  have hu : gauss ψ 1 = ∑ x : R, if x=0 then 0 else ψ x := by
    unfold gauss
    apply Fintype.sum_of_injective (fun v : Rˣ => (v:R)) Units.val_injective
    · intro i hi
      have h : ¬IsUnit i := fun hu => hi ⟨hu.unit,hu.unit_spec⟩
      simp at h
      simp [h]
    intro u
    rw [MulChar.one_apply_coe,one_mul,ite_eq_right u.ne_zero]
  have he : gauss ψ 1 + 1 = ∑ x, ψ x := by
    rw [hu,show (1:ℂ) = ∑ x : R, if x=0 then ψ x else 0 by simp, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp
  exact eq_neg_of_add_eq_zero_left (he.trans hs)

theorem field_coeff (hp : ψ.IsPrimitive) (χ : MulChar R ℂ) :
    primCoeff ψ χ = gauss ψ χ ^ 3 + (if χ=1 then 1 else 0) := by
  unfold primCoeff
  simp only [full_field]
  by_cases hc : χ=1
  · subst χ
    norm_num [field_trivial hp]
  simp [hc]

variable [Fintype (MulChar R ℂ)]

theorem field_correction (hp : ψ.IsPrimitive) (z : Rˣ) :
    primitiveKernel ψ z =
       complete ψ z / (Fintype.card R : ℂ) +
       1/((Fintype.card R : ℂ) * (Fintype.card Rˣ : ℂ)) := by
  unfold primitiveKernel poly
  simp_rw [field_coeff hp,add_mul,sum_add_distrib,gauss_invert]
  have ho : (∑ χ : MulChar R ℂ, (if χ=1 then (1:ℂ) else 0)*χ z) = 1 := by
    simp [ite_mul]
  rw [ho,add_div]
  have hφ : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp

end QV.Cube
