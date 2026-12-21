import CubeParseval

/-! On rings with a self-annihilating square-zero ideal, non-full
characters contribute zero. No assumption on cyclicity of the unit group. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R] {I : Ideal R}

theorem kernel_hit (ha : MaxNull I) {t : R} (ht : ¬ IsUnit t) :
    ∃ x ∈ I, x ≠ 0 ∧ t*x=0 := by
  rw [isUnit_iff_mem_nonZeroDivisors_of_finite,mem_nonZeroDivisors_iff_right] at ht
  push Not at ht
  obtain ⟨y,hy,hye⟩ := ht
  by_cases h₁ : y ∈ I
  · exact ⟨y,h₁,hye,by rwa [mul_comm]⟩
  have hv := mt (ha y) h₁
  push Not at hv
  obtain ⟨a,h₂,h₃⟩ := hv
  exact ⟨y*a,I.mul_mem_left _ h₂,h₃,by rw [← mul_assoc,mul_comm t y,hy,zero_mul]⟩

def Hits (I : Ideal R) := ∀ t : R, ¬IsUnit t → ∃ x ∈ I, x ≠ 0 ∧ t*x=0

theorem hits_of_dual {J : Ideal R} (ha : Dual I J) (hs : I*I ≤ J) :
    Hits J := by
  intro t ht
  rw [isUnit_iff_mem_nonZeroDivisors_of_finite,mem_nonZeroDivisors_iff_right] at ht
  push Not at ht
  obtain ⟨y,hy,hye⟩ := ht
  by_cases h₁ : y ∈ J
  · exact ⟨y,h₁,hye,by rwa [mul_comm]⟩
  have hv := mt (ha y).mp h₁
  push Not at hv
  obtain ⟨a,h₂,h₃⟩ := hv
  have hz : t*(y*a)=0 := by rw [← mul_assoc,mul_comm t y,hy,zero_mul]
  by_cases h₄ : y*a ∈ J
  · exact ⟨y*a,h₄,h₃,hz⟩
  have hw := mt (ha (y*a)).mp h₄
  push Not at hw
  obtain ⟨b,h₅,h₆⟩ := hw
  exact ⟨y*a*b,hs (Ideal.mul_mem_mul (I.mul_mem_left _ h₂) h₅),h₆,
    by rw [← mul_assoc,hz,zero_mul]⟩

theorem nonconstant_hit (ha : Hits I) {ψ : AddChar R ℂ}
    (hp : ψ.IsPrimitive) {t : R} (ht : ¬ IsUnit t) :
    ∃ a : I, ψ a ≠ 1 ∧ t*a.val=0 := by
  obtain ⟨x,hx,hne,hz⟩ := ha t ht
  have hh : ∃ y, ψ (x*y) ≠ 1 := by
    by_contra! hf
    apply hp hne
    ext y
    exact hf y
  obtain ⟨y,hy⟩ := hh
  exact ⟨⟨x*y,I.mul_mem_right _ hx⟩,hy, by
    change t*(x*y)=0
    rw [← mul_assoc,hz,zero_mul]⟩

theorem imprimitive_gauss (h : Null I) (ha : Hits I) {ψ : AddChar R ℂ}
    (hp : ψ.IsPrimitive) {χ : MulChar R ℂ} (hc : ¬ Full χ) : gauss ψ χ = 0 := by
  unfold Full at hc
  push Not at hc
  obtain ⟨t,ht,htc⟩ := hc
  obtain ⟨a,ha₁,ha₀⟩ := nonconstant_hit ha hp ht
  have hin : Function.Injective (fun u : Rˣ => translate h u a) := by
    intro u v hu
    apply Units.ext
    have hh := congrArg Units.val hu
    simpa only [translate_val,add_left_inj] using hh
  have hs (u : Rˣ) : χ (↑(translate h u a)⁻¹ : R) = χ (↑u⁻¹ : R) := by
    have hv := htc (translate h u a * u⁻¹) (by
      rw [Units.val_mul,translate_val,← mul_assoc,mul_add,ha₀,add_zero,mul_assoc]
      simp)
    rw [Units.val_mul,map_mul] at hv
    calc
      _ = χ (↑(translate h u a)⁻¹ : R) * (χ (translate h u a) * χ (↑u⁻¹ : R)) := by
           rw [hv,mul_one]
      _ = χ (↑u⁻¹ : R) := by rw [← mul_assoc,← map_mul,← Units.val_mul,
        inv_mul_cancel,Units.val_one,map_one,one_mul]
  refine eq_zero_of_mul_eq_self_left ha₁ ?_
  unfold gauss
  rw [mul_sum]
  refine Fintype.sum_bijective _ ⟨hin,Finite.surjective_of_injective hin⟩ _ _ fun u => ?_
  rw [hs,translate_val,AddChar.map_add_eq_mul]
  ring

variable [Fintype (MulChar R ℂ)]

omit [Fintype (MulChar R ℂ)] in
theorem all_contribute (h : Null I) (ha : Hits I) {ψ : AddChar R ℂ}
    (hp : ψ.IsPrimitive) (χ : MulChar R ℂ) :
    primCoeff ψ χ = gauss ψ χ ^ 3 := by
  unfold primCoeff
  split_ifs with hc
  · rfl
  rw [imprimitive_gauss h ha hp hc,zero_pow (by decide : 3 ≠ 0)]

theorem primitive_complete (h : Null I) (ha : Hits I) {ψ : AddChar R ℂ}
    (hp : ψ.IsPrimitive) (z : Rˣ) :
    primitiveKernel ψ z = complete ψ z / (Fintype.card R : ℂ) := by
  unfold primitiveKernel poly
  simp_rw [all_contribute h ha hp]
  rw [gauss_invert]
  have hφ : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp

end QV.Cube
