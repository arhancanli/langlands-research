import Project

/-! Upper triangular representatives and the integral height of a vertex.
No measure theory is needed for right-invariant compactly supported functions. -/
noncomputable section
namespace QV.BT
variable {F : Type*} [Field F]
def Upper (A : G₂ F) : Prop := A.val 1 0 = 0

theorem triangular_det {A : G₂ F} (ha : Upper A) :
    det2 A = A.val 0 0 * A.val 1 1 := by
  rw [det2, Matrix.det_fin_two, show A.val 1 0 = 0 from ha, mul_zero, sub_zero]

theorem ends {A : G₂ F} (ha : Upper A) : A.val 0 0 ≠ 0 ∧ A.val 1 1 ≠ 0 := by
  have h := det_ne A
  rw [triangular_det ha] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

theorem Upper.mul {A B : G₂ F} (ha : Upper A) (hb : Upper B) : Upper (A*B) := by
  unfold Upper at *
  simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

theorem Upper.inv {A : G₂ F} (ha : Upper A) : Upper A⁻¹ := by
  unfold Upper at *
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.smul_apply,
    Matrix.adjugate_fin_two]
  simp [ha]

def lowShear (x : F) : G₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;x,1] (by simp [Matrix.det_fin_two])
theorem lowShear_val (x : F) : (lowShear x).val = !![1,0;x,1] := rfl

namespace Discrete
variable (v : Discrete F)

def ht (A : G₂ F) : ℤ := v.ord (A.val 0 0) - v.ord (A.val 1 1)
theorem ht_mul {A B : G₂ F} (ha : Upper A) (hb : Upper B) :
    v.ht (A*B) = v.ht A + v.ht B := by
  have h0 : (A*B).val 0 0 = A.val 0 0 * B.val 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, show B.val 1 0 = 0 from hb]
  have h1 : (A*B).val 1 1 = A.val 1 1 * B.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, show A.val 1 0 = 0 from ha]
  unfold ht
  rw [h0, h1, v.mul (ends ha).1 (ends hb).1, v.mul (ends ha).2 (ends hb).2]
  omega

theorem ht_bounds {A : G₂ F} (ha : Upper A) :
    -(v.disp A : ℤ) ≤ v.ht A ∧ v.ht A ≤ v.disp A ∧
    ∃ k : ℕ, v.ht A + 2 * k = v.disp A := by
  have l := v.val_of (v.lower A 0 0) (ends ha).1
  have r := v.val_of (v.lower A 1 1) (ends ha).2
  have d := v.disp_eq A
  rw [triangular_det ha, v.mul (ends ha).1 (ends ha).2] at d
  unfold ht
  refine ⟨by omega,by omega,(v.ord (A.val 1 1) - v.low A).toNat,by omega⟩

theorem ht_eq {A B : G₂ F} (ha : Upper A) (hb : Upper B) (e : v.tag A = v.tag B) :
    v.ht A = v.ht B := by
  have m := (v.tag_eq _ _).mp e
  have d := v.mem_K.mp m
  obtain ⟨l,r,_⟩ := v.ht_bounds (ha.inv.mul hb)
  have h := v.ht_mul ha (ha.inv.mul hb)
  rw [mul_inv_cancel_left] at h
  omega

theorem lowShear_mem {x : F} (h : v.B 0 x) : lowShear x ∈ v.K := by
  apply v.integral_zero
  · intro i j
    rw [lowShear_val]
    fin_cases i <;> fin_cases j
    · exact v.b1
    · exact v.b0 _
    · exact h
    · exact v.b1
  · simp [det2, lowShear_val, Matrix.det_fin_two]

theorem clear_row (A : G₂ F) (hn : A.val 1 1 ≠ 0)
    (hb : v.B (v.ord (A.val 1 1)) (A.val 1 0)) :
    ∃ k : G₂ F, k ∈ v.K ∧ Upper (A*k) := by
  have h := v.bneg (v.bdiv hb hn)
  rw [sub_self] at h
  refine ⟨_,v.lowShear_mem h, ?_⟩
  unfold Upper
  rw [Units.val_mul,lowShear_val]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hn]

theorem iwasawa (A : G₂ F) : ∃ k : G₂ F, k ∈ v.K ∧ Upper (A*k) := by
  by_cases hu : A.val 1 0 = 0
  · exact ⟨1,v.K.one_mem, by rw [mul_one]; exact hu⟩
  by_cases hb : A.val 1 1 ≠ 0 ∧ v.ord (A.val 1 1) ≤ v.ord (A.val 1 0)
  · exact v.clear_row A hb.1 (Or.inr hb.2)
  have h0 : (A*sw F).val 1 0 = A.val 1 1 := by
    simp [sw_val, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (A*sw F).val 1 1 = A.val 1 0 := by
    simp [sw_val, Matrix.mul_apply, Fin.sum_univ_two]
  have h : v.B (v.ord ((A*sw F).val 1 1)) ((A*sw F).val 1 0) := by
    rw [h0,h1]
    by_cases he : A.val 1 1 = 0
    · exact Or.inl he
    exact Or.inr (le_of_not_ge (fun e => hb ⟨he,e⟩))
  obtain ⟨k,hk,he⟩ := v.clear_row _ (h1.symm ▸ hu) h
  exact ⟨_,v.K.mul_mem v.disp_sw hk,by rw [← mul_assoc]; exact he⟩

theorem upper_exists (x : v.Vertex) : ∃ A : G₂ F, Upper A ∧ v.tag A = x := by
  obtain ⟨A,rfl⟩ := v.tag_surj x
  obtain ⟨k,hk,h⟩ := v.iwasawa A
  exact ⟨A*k,h,v.tag_mul _ _ hk⟩

def height (x : v.Vertex) : ℤ := v.ht (v.upper_exists x).choose
theorem height_tag {A : G₂ F} (h : Upper A) : v.height (v.tag A) = v.ht A := by
  exact v.ht_eq (v.upper_exists (v.tag A)).choose_spec.1 h
    (v.upper_exists (v.tag A)).choose_spec.2

@[simp] theorem height_root : v.height v.root = 0 := by
  rw [root,v.height_tag (show Upper (1 : G₂ F) by simp [Upper])]
  simp [ht]

theorem height_translate {A : G₂ F} (ha : Upper A) (x : v.Vertex) :
    v.height (A • x) = v.ht A + v.height x := by
  obtain ⟨B,hb,rfl⟩ := v.upper_exists x
  rw [v.act,v.height_tag (ha.mul hb),v.ht_mul ha hb,v.height_tag hb]

theorem height_bounds (x : v.Vertex) :
    -(v.dist v.root x : ℤ) ≤ v.height x ∧ v.height x ≤ v.dist v.root x ∧
    ∃ k : ℕ, v.height x + 2 * k = v.dist v.root x := by
  obtain ⟨B,hb,rfl⟩ := v.upper_exists x
  rw [v.dist_root,v.height_tag hb]
  exact v.ht_bounds hb

@[simp] theorem height_branch (r : F) : v.height (v.tag (v.branch r)) = 1 := by
  rw [v.height_tag (show Upper (v.branch r) by simp [Upper,branch_val])]
  simp [ht, branch_val,v.uniform]

@[simp] theorem height_north : v.height (v.tag v.north) = -1 := by
  rw [v.height_tag (show Upper v.north by simp [Upper,north_val])]
  simp [ht,north_val,v.uniform]

#print axioms QV.BT.Discrete.iwasawa
#print axioms QV.BT.Discrete.height_translate
end Discrete
end QV.BT
