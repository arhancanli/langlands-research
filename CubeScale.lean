import CubeResidue

/-! Lift the simultaneous residue solution and use multiplication in the
quadratic algebra to obtain a permutation on each ideal squared. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R] [Finite R]

def sameOne (x : R) := ∀ M : MaxSet R, red M x = 1

theorem square_one (h2 : IsUnit (2:R)) {u : R} (hu : sameOne u) :
    ∃ x : R, x^2=u := by
  let f (v : {x : R // sameOne x}) : {x : R // sameOne x} :=
    ⟨v.val^2,fun M => by rw [map_pow,v.property M,one_pow]⟩
  have hi : Function.Injective f := by
    intro v w h
    have he : v.val^2=w.val^2 := congrArg Subtype.val h
    have ha : IsUnit (v.val+w.val) := by
      apply red_unit
      intro M
      rw [map_add,v.property M,w.property M,one_add_one_eq_two]
      simpa only [map_ofNat] using h2.map (red M)
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply ha.mul_left_cancel
    rw [mul_zero]
    linear_combination he
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨u,hu⟩
  exact ⟨x.val,congrArg Subtype.val hx⟩

theorem unit_form (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) (u : Rˣ) :
    ∃ a b : R, form a b = u.val := by
  obtain ⟨a,b,he⟩ := residue_repr h2 h3 u.val
  have h₀ : IsUnit (form a b) := red_unit fun M => by
    rw [he M]
    exact u.isUnit.map (red M)
  let v := h₀.unit
  have hv : v.val = form a b := h₀.unit_spec
  have hu : sameOne (u.val*(↑v⁻¹ : R)) := by
    intro M
    rw [map_mul,← he M,← hv,← map_mul]
    simp
  obtain ⟨x,hx⟩ := square_one h2 hu
  refine ⟨x*a,x*b,?_⟩
  calc
    _ = x^2 * form a b := by unfold form; ring
    _ = u.val := by rw [hx,← hv,mul_assoc]; simp

omit [Finite R] in
theorem form_mul (a b x y : R) :
    form (a*x-b*y) (b*x+(a+b)*y) = form a b * form x y := by
  unfold form
  ring

variable {I : Ideal R}

def rotate (a b : R) (v : I × I) : I × I :=
  (⟨a*v.1.val-b*v.2.val,
       I.sub_mem (I.mul_mem_left _ v.1.property) (I.mul_mem_left _ v.2.property)⟩,
   ⟨b*v.1.val+(a+b)*v.2.val,
       I.add_mem (I.mul_mem_left _ v.1.property) (I.mul_mem_left _ v.2.property)⟩)

omit [Finite R] in
theorem rotate_inj {a b : R} (h : IsUnit (form a b)) :
    Function.Injective (rotate (I:=I) a b) := by
  intro x y he
  have h₁ := congrArg (fun t : I × I => t.1.val) he
  have h₂ := congrArg (fun t : I × I => t.2.val) he
  simp only [rotate] at h₁ h₂
  apply Prod.ext
  · apply Subtype.ext
    apply h.mul_left_cancel
    unfold form
    linear_combination (a+b)*h₁ + b*h₂
  · apply Subtype.ext
    apply h.mul_left_cancel
    unfold form
    linear_combination -b*h₁ + a*h₂

def quad (I : Ideal R) [Fintype I] (ψ : AddChar R ℂ) :=
  ∑ v : I × I, ψ (form v.1.val v.2.val)

theorem quad_scale [Fintype I] (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (ψ : AddChar R ℂ) (u : Rˣ) :
    (∑ v : I × I, ψ (u.val * form v.1.val v.2.val)) = quad I ψ := by
  obtain ⟨a,b,he⟩ := unit_form h2 h3 u
  have h : IsUnit (form a b) := he.symm ▸ u.isUnit
  have hi := rotate_inj (I:=I) h
  refine Fintype.sum_bijective _ ⟨hi,Finite.surjective_of_injective hi⟩ _ _ fun v => ?_
  simp only [rotate,form_mul,he]

end QV.Cube
