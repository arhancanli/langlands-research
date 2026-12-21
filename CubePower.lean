import CubeStation

/-! A complete primitive character identity for every ideal power with
exponent at least two, including odd exponents and nonprincipal ideals. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {A : Type*} [CommRing A] [IsDedekindDomain A] {U I J : Ideal A}

def part (U I : Ideal A) : Ideal (A ⧸ U) := I.map (Ideal.Quotient.mk U)

theorem part_dual (hi : I ≠ 0) (hu : J*I=U) :
    Dual (part U I) (part U J) := by
  intro x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    suffices hz : z ∈ J from Ideal.mem_map_of_mem _ hz
    apply (Ideal.span_singleton_le_iff_mem J).mp
    rw [← Ideal.dvd_iff_le,← mul_dvd_mul_iff_right hi,Ideal.dvd_iff_le,
       Ideal.span_singleton_mul_le_iff,hu]
    intro y hy
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul]
    exact hx _ (Ideal.mem_map_of_mem _ hy)
  · intro hx y hy
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hx
    obtain ⟨b,hb,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hy
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hu ▸ (Ideal.mul_mem_mul ha hb)

omit [IsDedekindDomain A] in
theorem part_square (hs : I*I ≤ J) : part U I * part U I ≤ part U J := by
  unfold part
  rw [← Ideal.map_mul]
  exact Ideal.map_mono hs

theorem conductor_formula [Fintype (A ⧸ U)] [Fintype (MulChar (A ⧸ U) ℂ)]
    {ψ : AddChar (A ⧸ U) ℂ} (hp : ψ.IsPrimitive) (h2 : IsUnit (2 : A ⧸ U))
    (h3 : IsUnit (3 : A ⧸ U)) (hi : I ≠ 0) (hj : J ≠ 0)
    (hu : J*I=U) (hl : J ≤ I) (hs : I*I ≤ J) :
    (∃ κ : ℂ, κ * star κ=1 ∧ ∀ z, primitiveKernel ψ z = κ * roots ψ z) ∧
      ∀ B T, corr (primitiveKernel ψ) ψ B T = cubicCorr ψ B T := by
  let _ : Fintype (part U I) := Fintype.ofFinite _
  let _ : Fintype (part U J) := Fintype.ofFinite _
  have hd := part_dual hi hu
  have hd' := part_dual hj ((mul_comm I J).trans hu)
  have hlo : part U J ≤ part U I := Ideal.map_mono hl
  exact ⟨⟨scalar (part U I) ψ,scalar_unit hp hd hlo h3,
        primitive_general hp hd hd' hlo (part_square hs) h2 h3⟩,
          general_corr hp hd hd' hlo (part_square hs) h2 h3⟩

theorem ideal_power (P : Ideal A) (r : ℕ) (hr : 2 ≤ r) (hP : P ≠ 0)
    [Fintype (A ⧸ P^r)] [Fintype (MulChar (A ⧸ P^r) ℂ)]
    {ψ : AddChar (A ⧸ P^r) ℂ} (hp : ψ.IsPrimitive) (h2 : IsUnit (2 : A ⧸ P^r))
    (h3 : IsUnit (3 : A ⧸ P^r)) :
    (∃ κ : ℂ, κ * star κ=1 ∧ ∀ z, primitiveKernel ψ z = κ * roots ψ z) ∧
      ∀ B T, corr (primitiveKernel ψ) ψ B T = cubicCorr ψ B T := by
  apply conductor_formula (I:=P^(r/2)) (J:=P^(r-r/2)) hp h2 h3
  · exact pow_ne_zero _ hP
  · exact pow_ne_zero _ hP
  · rw [← pow_add,Nat.sub_add_cancel (by omega : r/2 ≤ r)]
  · exact Ideal.pow_le_pow_right (by omega)
  · rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)

end QV.Cube
