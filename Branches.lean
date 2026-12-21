import Vertices

/-! The first sphere of the matrix quotient, enumerated by the projective
line of the residue field. All congruences here are modulo the uniformizer. -/
noncomputable section
namespace QV.BT
variable {F : Type*} [Field F]

def adj (A : G₂ F) := scale (Matrix.GeneralLinearGroup.det A) * A⁻¹

theorem adj_val (A : G₂ F) : (adj A).val = A.val.adjugate := by
  ext i j
  rw [adj, scale_val, Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  change det2 A * ((det2 A)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (det_ne A)]

@[simp] theorem adj_det (A : G₂ F) : det2 (adj A) = det2 A := by
  rw [adj, det_product, det_scale, det_inv]
  change (det2 A)^2 * (det2 A)⁻¹ = _
  rw [sq, mul_assoc, mul_inv_cancel₀ (det_ne A), mul_one]

namespace Discrete
variable (v : Discrete F)
theorem dist_adj (A B : G₂ F) :
    v.dist (v.tag A) (v.tag B) = v.disp (adj A * B) := v.adj_dist A B _

theorem first_eq (A B : G₂ F) (ha : v.ord (det2 A) = 1) (hb : v.ord (det2 B) = 1) :
    v.tag A = v.tag B ↔ v.bounded (adj A * B) 1 := by
  rw [← v.dist_zero, v.dist_adj]
  have d := v.disp_eq (adj A * B)
  rw [det_product, v.mul (det_ne _) (det_ne _), adj_det, ha, hb] at d
  constructor
  · intro h i j
    exact v.weaken (v.lower _ i j) (by omega)
  · intro h
    have := v.le_low h
    omega

def branch (x : F) : G₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![v.π,x;0,1]
    (by simp [Matrix.det_fin_two, v.π_ne])
def north : G₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,v.π]
    (by simp [Matrix.det_fin_two, v.π_ne])

theorem branch_val (x : F) : (v.branch x).val = !![v.π,x;0,1] := rfl
theorem north_val : (v.north).val = !![1,0;0,v.π] := rfl
@[simp] theorem branch_det (x : F) : det2 (v.branch x) = v.π := by
  simp [det2, branch_val, Matrix.det_fin_two]
@[simp] theorem north_det : det2 (v.north) = v.π := by
  simp [det2, north_val, Matrix.det_fin_two]

theorem branch_disp {x : F} (hx : v.B 0 x) : v.disp (v.branch x) = 1 := by
  have l : v.low (v.branch x) = 0 := by
    refine v.low_eq ?_ 1 1 (by simp [branch_val]) (by simp [branch_val])
    intro i j
    rw [branch_val]
    fin_cases i <;> fin_cases j
    · exact v.weaken v.bπ (by decide)
    · exact hx
    · exact v.b0 _
    · exact v.b1
  simp [disp, l, v.uniform]

@[simp] theorem north_disp : v.disp v.north = 1 := by
  have l : v.low v.north = 0 := by
    refine v.low_eq ?_ 0 0 (by simp [north_val]) (by simp [north_val])
    intro i j
    rw [north_val]
    fin_cases i <;> fin_cases j
    · exact v.b1
    · exact v.b0 _
    · exact v.b0 _
    · exact v.weaken v.bπ (by decide)
  simp [disp, l, v.uniform]

theorem on_branch (x : F) (A : G₂ F) (h : v.bounded A 0) (hd : v.ord (det2 A) = 1) :
    v.tag (v.branch x) = v.tag A ↔
      ∀ j, v.B 1 (A.val 0 j - x * A.val 1 j) := by
  rw [v.first_eq _ _ (by rw [branch_det, v.uniform]) hd]
  have m (j : I₂) : (adj (v.branch x) * A).val 0 j =
      A.val 0 j - x * A.val 1 j := by
    simp [adj_val, Matrix.adjugate_fin_two, branch_val, Matrix.mul_apply, Fin.sum_univ_two,
      sub_eq_add_neg]
  constructor
  · intro b j
    rw [← m]
    exact b 0 j
  · intro b i j
    fin_cases i
    · exact (m j).symm ▸ b j
    · have h1 : (adj (v.branch x) * A).val 1 j = v.π * A.val 1 j := by
        simp [adj_val, Matrix.adjugate_fin_two, branch_val, Matrix.mul_apply, Fin.sum_univ_two]
      exact h1.symm ▸ v.bmul v.bπ (h 1 j)

theorem on_north (A : G₂ F) (h : v.bounded A 0) (hd : v.ord (det2 A) = 1) :
    v.tag v.north = v.tag A ↔ ∀ j, v.B 1 (A.val 1 j) := by
  rw [v.first_eq _ _ (by rw [north_det, v.uniform]) hd]
  have m (j : I₂) : (adj v.north * A).val 1 j = A.val 1 j := by
    simp [adj_val, Matrix.adjugate_fin_two, north_val, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro b j
    rw [← m]
    exact b 1 j
  · intro b i j
    fin_cases i
    · have h0 : (adj v.north * A).val 0 j = v.π * A.val 0 j := by
        simp [adj_val, Matrix.adjugate_fin_two, north_val, Matrix.mul_apply, Fin.sum_univ_two]
      exact h0.symm ▸ v.bmul v.bπ (h 0 j)
    · exact (m j).symm ▸ b j

structure Digits (ι : Type*) [Zero ι] where
  rep : ι → F
  zero : rep 0 = 0
  integral : ∀ i, v.B 0 (rep i)
  cover : ∀ x, v.B 0 x → ∃ i, v.B 1 (x - rep i)
  sep : ∀ i j, v.B 1 (rep i - rep j) → i = j

variable {v} {ι : Type*} [Zero ι] (R : v.Digits ι)
namespace Digits

theorem nz (i : ι) (hi : i ≠ 0) : R.rep i ≠ 0 ∧ v.ord (R.rep i) = 0 := by
  have h : ¬v.B 1 (R.rep i) := fun h => hi (R.sep i 0 (by simpa [R.zero] using h))
  have ne : R.rep i ≠ 0 := fun e => h (Or.inl e)
  have b := v.val_of (R.integral i) ne
  have l : ¬1 ≤ v.ord (R.rep i) := fun hl => h (Or.inr hl)
  exact ⟨ne, by omega⟩

def ray : Option ι → v.Vertex
  | none => v.tag v.north
  | some i => v.tag (v.branch (R.rep i))

theorem radius (i : Option ι) : v.dist v.root (R.ray i) = 1 := by
  cases i with
  | none => rw [ray, v.dist_root, v.north_disp]
  | some j => rw [ray, v.dist_root, v.branch_disp (R.integral j)]

theorem integral_branch (i : ι) : v.bounded (v.branch (R.rep i)) 0 := by
  intro k l
  rw [branch_val]
  fin_cases k <;> fin_cases l
  · exact v.weaken v.bπ (by decide)
  · exact R.integral i
  · exact v.b0 _
  · exact v.b1

theorem north_ne (i : ι) : R.ray none ≠ R.ray (some i) := by
  intro h
  have b := (v.on_north _ (R.integral_branch i) (by rw [branch_det, v.uniform])).mp h 1
  have r : v.B 1 1 := b
  have := v.val_of r one_ne_zero
  rw [v.ord_one] at this
  omega

theorem injective : Function.Injective R.ray := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (R.north_ne j h).elim
  · exact (R.north_ne i h.symm).elim
  · have b := (v.on_branch (R.rep i) _ (R.integral_branch j)
        (by rw [branch_det, v.uniform])).mp h 1
    have c : v.B 1 (R.rep j - R.rep i * 1) := b
    rw [mul_one] at c
    exact congrArg some (R.sep j i c).symm

theorem minor (A : G₂ F) (hd : v.ord (det2 A) = 1) (k j : I₂) :
    v.B 1 (A.val 0 k * A.val 1 j - A.val 0 j * A.val 1 k) := by
  have h : v.B 1 (det2 A) := Or.inr hd.ge
  rw [det2, Matrix.det_fin_two] at h
  fin_cases k <;> fin_cases j
  · rw [sub_self]; exact v.b0 _
  · exact h
  · rw [← neg_sub]
    exact v.bneg h
  · rw [sub_self]; exact v.b0 _

theorem finite_slope (A : G₂ F) (h : v.bounded A 0) (hd : v.ord (det2 A) = 1)
    (j : I₂) (hj : ¬v.B 1 (A.val 1 j)) :
    ∃ i, v.tag (v.branch (R.rep i)) = v.tag A := by
  have ne : A.val 1 j ≠ 0 := fun e => hj (Or.inl e)
  have l : ¬1 ≤ v.ord (A.val 1 j) := fun e => hj (Or.inr e)
  have lo := v.val_of (h 1 j) ne
  have o : v.ord (A.val 1 j) = 0 := by omega
  have hq := v.bdiv (h 0 j) ne
  rw [o, sub_zero] at hq
  obtain ⟨i,hi⟩ := R.cover _ hq
  have hi' : v.B 1 (A.val 0 j - R.rep i * A.val 1 j) := by
    have hh := v.bmul hi (h 1 j)
    rw [sub_mul, div_mul_cancel₀ _ ne, add_zero] at hh
    exact hh
  refine ⟨i, (v.on_branch _ A h hd).mpr ?_⟩
  intro k
  have m := v.badd (minor A hd k j) (v.bmul hi' (h 1 k))
  have e : A.val 0 k * A.val 1 j - A.val 0 j * A.val 1 k +
      (A.val 0 j - R.rep i * A.val 1 j) * A.val 1 k =
      (A.val 0 k - R.rep i * A.val 1 k) * A.val 1 j := by ring
  rw [e] at m
  have d := v.bdiv m ne
  rw [mul_div_cancel_right₀ _ ne, o, sub_zero] at d
  exact d

theorem covers (x : v.Vertex) (h : v.dist v.root x = 1) :
    ∃ i, R.ray i = x := by
  obtain ⟨A,rfl⟩ := v.tag_surj x
  rw [v.dist_root] at h
  obtain ⟨u,hu,hd,_⟩ := v.normalize A
  rw [h, Nat.cast_one] at hd
  have e : v.tag (scale u * A) = v.tag A := v.scalar_trivial u (v.tag A)
  by_cases hn : ∀ j, v.B 1 ((scale u * A).val 1 j)
  · exact ⟨none, ((v.on_north _ hu hd).mpr hn).trans e⟩
  · push Not at hn
    obtain ⟨j,hj⟩ := hn
    obtain ⟨i,hi⟩ := R.finite_slope _ hu hd j hj
    exact ⟨some i,hi.trans e⟩

#print axioms QV.BT.Discrete.Digits.covers
end Digits
end Discrete
end QV.BT
