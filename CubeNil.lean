import CubeEnergy

/-! Lifting cubic roots through a cube-zero ideal. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R] {I J : Ideal R}

def TripleNull (I : Ideal R) := ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a*b*c=0

theorem nil_of_dual (hd : Dual I J) (hs : I*I ≤ J) : TripleNull I := by
  intro a ha b hb c hc
  exact (hd _).mpr (hs (Ideal.mul_mem_mul ha hb)) c hc

theorem unit_near (h : TripleNull I) {x y : R} (hy : IsUnit y)
    (hd : x-y ∈ I) : IsUnit x := by
  let u := hy.unit
  have ha : (↑u⁻¹:R)*(x-y) ∈ I := I.mul_mem_left _ hd
  have hn : IsNilpotent ((↑u⁻¹:R)*(x-y)) := by
    refine ⟨3,?_⟩
    rw [pow_succ,sq]
    exact h _ ha _ ha _ ha
  have hu := u.isUnit.mul hn.isUnit_one_add
  rw [mul_add,mul_one,← mul_assoc,u.mul_inv,one_mul,hy.unit_spec] at hu
  simpa only [add_sub_cancel] using hu

theorem cubes_inj (h : TripleNull I) (h3 : IsUnit (3:R)) (x y : Rˣ)
    (hd : x.val-y.val ∈ I) (he : x^3=y^3) : x=y := by
  have hf : IsUnit (form x.val y.val) := by
    apply unit_near h (h3.mul (y.isUnit.pow 2))
    rw [show form x.val y.val - 3*y.val^2 = (x.val+2*y.val)*(x.val-y.val)
        by unfold form; ring]
    exact I.mul_mem_left _ hd
  have hh : x.val^3=y.val^3 := by rw [← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val,he]
  apply Units.ext
  rw [← sub_eq_zero]
  apply hf.mul_left_cancel
  rw [mul_zero]
  unfold form
  linear_combination hh

theorem congr_cube {x y : Rˣ} (hd : x.val-y.val ∈ I) :
    (x^3).val-(y^3).val ∈ I := by
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    show x.val^3-y.val^3=form x.val y.val * (x.val-y.val) by unfold form; ring]
  exact I.mul_mem_left _ hd

variable [Finite R]

theorem cube_hensel (h : TripleNull I) (h3 : IsUnit (3:R))
    (y z : Rˣ) (hz : z.val - (y^3).val ∈ I) :
    ∃ x : Rˣ, x^3=z ∧ x.val-y.val ∈ I := by
  let S := {u : Rˣ // u.val-(1:Rˣ).val ∈ I}
  let f : S → S := fun u => ⟨u.val^3,by simpa using congr_cube u.property⟩
  have hi : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact cubes_inj h h3 u.val v.val
      (by simpa using I.sub_mem u.property v.property) (congrArg Subtype.val he)
  have hu : (z*(y^3)⁻¹).val-(1:Rˣ).val ∈ I := by
    have hh := I.mul_mem_right ((y^3)⁻¹).val hz
    rw [sub_mul,Units.mul_inv] at hh
    exact hh
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨z*(y^3)⁻¹,hu⟩
  refine ⟨x.val*y,?_,?_⟩
  · have he : x.val^3=z*(y^3)⁻¹ := congrArg Subtype.val hx
    rw [mul_pow,he, mul_assoc,inv_mul_cancel,mul_one]
  have hh := I.mul_mem_right y.val x.property
  simpa only [sub_mul,Units.val_one,one_mul,Units.val_mul] using hh

theorem stationary_root (h : TripleNull I) (h3 : IsUnit (3:R))
    (v : Triple R) (hv : stationary I v) :
    ∃ t : Rˣ, t^3 = product v ∧ t.val-v.2.2.val ∈ I := by
  apply cube_hensel h h3
  rcases v with ⟨x,y,z⟩
  simp only [product,Units.val_mul,Units.val_pow_eq_pow_val]
  rw [show x.val*y.val*z.val - z.val^3 =
    y.val*z.val*(x.val-z.val) + z.val^2*(y.val-z.val) by ring]
  exact I.add_mem (I.mul_mem_left _ hv.1) (I.mul_mem_left _ hv.2)

end QV.Cube
