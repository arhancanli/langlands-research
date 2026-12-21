import CubeNil

/-! Exact order-two Taylor expansion on the stationary blocks. -/
noncomputable section
namespace QV.Cube
variable {R : Type*} [CommRing R] {I : Ideal R}

def shift3 (h : TripleNull I) (t : Rˣ) (a : I) : Rˣ :=
    (unit_near h (x:=t.val+a.val) t.isUnit (by simp)).unit

@[simp] theorem shift3_val (h : TripleNull I) (t : Rˣ) (a : I) :
    (shift3 h t a).val = t.val+a.val := rfl

theorem form_mem (a b : I) : form a.val b.val ∈ I := by
  rw [form,sq,sq]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ a.property) (I.mul_mem_left _ b.property))
    (I.mul_mem_left _ b.property)

theorem form_null (h : TripleNull I) (a b c : I) :
    form a.val b.val * c.val = 0 := by
  rw [form,sq,sq,add_mul,add_mul,h _ a.property _ a.property _ c.property,
     h _ a.property _ b.property _ c.property,h _ b.property _ b.property _ c.property,
     zero_add,zero_add]

def offset (t : Rˣ) (a b : I) : I :=
  ⟨(↑t⁻¹:R)*form a.val b.val - (a.val+b.val),
     I.sub_mem (I.mul_mem_left _ (form_mem a b)) (I.add_mem a.property b.property)⟩

def block3 (h : TripleNull I) (t : Rˣ) (a b : I) : Triple R :=
  (shift3 h t a,shift3 h t b,shift3 h t (offset t a b))

theorem block3_stat (h : TripleNull I) (t : Rˣ) (a b : I) :
    stationary I (block3 h t a b) := by
  simp only [stationary,block3,shift3_val,add_sub_add_left_eq_sub]
  exact ⟨I.sub_mem a.property (offset t a b).property,
         I.sub_mem b.property (offset t a b).property⟩

theorem block3_phase (h : TripleNull I) (t : Rˣ) (a b : I) :
    phase (block3 h t a b) = 3*t.val + (↑t⁻¹:R)*form a.val b.val := by
  simp only [phase,block3,shift3_val,offset]
  ring

theorem near_form (h : TripleNull I) (t : Rˣ) (a b : I) :
    (t.val+a.val)*(t.val+b.val)*((↑t⁻¹:R)*form a.val b.val) =
      t.val * form a.val b.val := by
  have he : t.val*(↑t⁻¹:R)=1 := t.mul_inv
  linear_combination (t.val*form a.val b.val)*he +
    ((↑t⁻¹:R)*(t.val+b.val))*(form_null h a b a) +
    ((↑t⁻¹:R)*t.val)*(form_null h a b b)

theorem block3_product (h : TripleNull I) (t : Rˣ) (a b : I) :
    product (block3 h t a b) = t^3 := by
  apply Units.ext
  simp only [product,block3,Units.val_mul,shift3_val,offset,Units.val_pow_eq_pow_val]
  rw [mul_add,mul_sub,near_form h t a b]
  unfold form
  linear_combination -(h _ a.property _ b.property _ a.property) -
    (h _ a.property _ b.property _ b.property)

theorem block3_inj (h : TripleNull I) (h3 : IsUnit (3:R)) :
    Function.Injective (fun u : Rˣ × I × I => block3 h u.1 u.2.1 u.2.2) := by
  rintro ⟨t,a,b⟩ ⟨s,c,e⟩ he
  change block3 h t a b = block3 h s c e at he
  have ht := congrArg (fun v : Triple R => v.1.val) he
  have hb := congrArg (fun v : Triple R => v.2.1.val) he
  simp only [block3,shift3_val] at ht hb
  have hp := congrArg product he
  rw [block3_product, block3_product] at hp
  have hd : t.val-s.val ∈ I := by
    rw [show t.val-s.val=c.val-a.val by linear_combination ht]
    exact I.sub_mem c.property a.property
  have hts := cubes_inj h h3 t s hd hp
  subst s
  exact Prod.ext rfl (Prod.ext (Subtype.ext (add_left_cancel ht))
                              (Subtype.ext (add_left_cancel hb)))

variable [Finite R]

theorem exists_block3 (h : TripleNull I) (h3 : IsUnit (3:R))
    (v : Triple R) (hv : stationary I v) :
    ∃ (t : Rˣ) (a b : I), block3 h t a b = v := by
  obtain ⟨t,ht,hd⟩ := stationary_root h h3 v hv
  rcases v with ⟨x,y,z⟩
  change x.val-z.val ∈ I ∧ y.val-z.val ∈ I at hv
  change t.val-z.val ∈ I at hd
  let a : I := ⟨x.val-t.val,by simpa using I.sub_mem hv.1 hd⟩
  let b : I := ⟨y.val-t.val,by simpa using I.sub_mem hv.2 hd⟩
  have hx : shift3 h t a = x := Units.ext (by simp [a])
  have hy : shift3 h t b = y := Units.ext (by simp [b])
  have hp := block3_product h t a b
  simp only [product,block3,hx,hy,ht] at hp
  exact ⟨t,a,b,Prod.ext hx (Prod.ext hy (mul_left_cancel hp))⟩

end QV.Cube
