import CubeTriple
import CubeCorr

/-! Stationary phase and two-dilate correlation at every supported ideal. -/
noncomputable section
open Finset
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R] {I J : Ideal R}
variable [Fintype I] [Fintype J] {ψ : AddChar R ℂ}

omit [Fintype J] in
theorem stationary_sum3 (h : TripleNull I) (h2 : IsUnit (2:R))
    (h3 : IsUnit (3:R)) (z : Rˣ) (ψ : AddChar R ℂ) :
    ∑ v : Triple R, (if product v=z ∧ stationary I v then ψ (phase v) else 0) =
      quad I ψ * roots ψ z := by
  let g (v : Triple R) := if product v=z ∧ stationary I v then ψ (phase v) else 0
  let F (u : Rˣ × I × I) := block3 h u.1 u.2.1 u.2.2
  have ht : ∑ v, g v = ∑ u, g (F u) := by
    rw [← Finset.sum_image (block3_inj h h3).injOn (f:=g)]
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    by_cases hvs : stationary I v
    · obtain ⟨t,a,b,he⟩ := exists_block3 h h3 v hvs
      exact False.elim (hv (mem_image.mpr ⟨(t,a,b),mem_univ _,he⟩))
    · simp [g,hvs]
  change ∑ v, g v = _
  rw [ht,Fintype.sum_prod_type,roots,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [g,F,block3_product,block3_phase,block3_stat,and_true,AddChar.map_add_eq_mul]
  by_cases he : t^3=z
  · simp only [ite_eq_left he,← mul_sum]
    rw [quad_scale h2 h3 ψ t⁻¹,mul_comm]
  simp [he]

theorem complete_general (hp : ψ.IsPrimitive) (hd : Dual I J) (hd' : Dual J I)
    (hl : J ≤ I) (hs : I*I ≤ J) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) (z : Rˣ) :
    complete ψ z = quad I ψ * roots ψ z := by
  have hn : Null J := fun x hx y hy => (hd x).mpr hx _ (hl hy)
  rw [stationary_orth hp hn hd',stationary_sum3 (nil_of_dual hd hs) h2 h3]

variable [Fintype (MulChar R ℂ)]

omit [Fintype J] in
theorem primitive_general (hp : ψ.IsPrimitive) (hd : Dual I J) (hd' : Dual J I)
    (hl : J ≤ I) (hs : I*I ≤ J) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) (z : Rˣ) :
    primitiveKernel ψ z = scalar I ψ * roots ψ z := by
  let _ : Fintype J := Fintype.ofFinite _
  have hn : Null J := fun x hx y hy => (hd x).mpr hx _ (hl hy)
  rw [primitive_complete hn (hits_of_dual hd hs) hp,complete_general hp hd hd' hl hs h2 h3]
  rw [scalar,div_mul_eq_mul_div]

omit [Fintype J] in
theorem general_corr (hp : ψ.IsPrimitive) (hd : Dual I J) (hd' : Dual J I)
    (hl : J ≤ I) (hs : I*I ≤ J) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (B : Rˣ) (T : R) :
    corr (primitiveKernel ψ) ψ B T = cubicCorr ψ B T := by
  let _ : Fintype J := Fintype.ofFinite _
  exact scaled_corr ψ B T (scalar_unit hp hd hl h3) _
    (primitive_general hp hd hd' hl hs h2 h3)

end QV.Cube
