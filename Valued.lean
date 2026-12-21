import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-! An integral displacement on GL₂. The value of ord at zero plays no role. -/
noncomputable section
open Matrix
open scoped MatrixGroups
namespace QV.BT

abbrev I₂ := Fin 2
abbrev M₂ (F : Type*) := Matrix I₂ I₂ F
abbrev G₂ (F : Type*) [Field F] := GL I₂ F

structure Discrete (F : Type*) [Field F] where
  ord : F → ℤ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  triangle : ∀ {x y}, x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  π : F
  π_ne : π ≠ 0
  uniform : ord π = 1

variable {F : Type*} [Field F]
def det2 (A : G₂ F) : F := (A.val : M₂ F).det
theorem det_ne (A : G₂ F) : det2 A ≠ 0 := (GeneralLinearGroup.det A).ne_zero
@[simp] theorem det_product (A B : G₂ F) : det2 (A*B) = det2 A * det2 B := det_mul _ _
@[simp] theorem det_inv (A : G₂ F) : det2 A⁻¹ = (det2 A)⁻¹ := by
  change (GeneralLinearGroup.det A⁻¹).val = (GeneralLinearGroup.det A).val⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val]
@[simp] theorem det_one : det2 (1 : G₂ F) = 1 := Matrix.det_one

namespace Discrete
variable (v : Discrete F) {x y : F} {m n : ℤ}
@[simp] theorem ord_one : v.ord 1 = 0 := by
  have h := v.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

@[simp] theorem ord_neg (x : F) : v.ord (-x) = v.ord x := by
  by_cases h : x = 0
  · simp [h]
  have r := v.mul (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
  rw [neg_mul_neg, v.mul h h] at r
  omega

theorem ord_inv (hx : x ≠ 0) : v.ord x⁻¹ = -v.ord x := by
  have r := v.mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.ord_one] at r
  omega

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x/y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.mul hx (inv_ne_zero hy), v.ord_inv hy, sub_eq_add_neg]

@[simp] theorem ord_pow (n : ℕ) : v.ord (v.π ^ n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, v.mul (pow_ne_zero _ v.π_ne) v.π_ne, ih, v.uniform, Nat.cast_succ]

def B (n : ℤ) (x : F) : Prop := x = 0 ∨ n ≤ v.ord x
@[simp] theorem b0 (n : ℤ) : v.B n 0 := Or.inl rfl
@[simp] theorem b1 : v.B 0 1 := Or.inr (le_of_eq v.ord_one.symm)
theorem bπ : v.B 1 v.π := Or.inr (le_of_eq v.uniform.symm)

theorem val_of (h : v.B n x) (hx : x ≠ 0) : n ≤ v.ord x := h.resolve_left hx
theorem weaken (h : v.B m x) (hm : n ≤ m) : v.B n x :=
  h.imp_right (le_trans hm)
theorem bneg (h : v.B n x) : v.B n (-x) := by simpa [B] using h
theorem badd (hx : v.B n x) (hy : v.B n y) : v.B n (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x+y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (v.triangle h))

theorem bsub (hx : v.B n x) (hy : v.B n y) : v.B n (x-y) := by
  rw [sub_eq_add_neg]
  exact v.badd hx (v.bneg hy)

theorem bmul (hx : v.B n x) (hy : v.B m y) : v.B (n+m) (x*y) := by
  by_cases h : x = 0
  · simp [h]
  by_cases k : y = 0
  · simp [k]
  exact Or.inr (by rw [v.mul h k]; exact add_le_add (v.val_of hx h) (v.val_of hy k))

theorem bdiv (hx : v.B n x) (hy : y ≠ 0) : v.B (n-v.ord y) (x/y) := by
  by_cases h : x = 0
  · simp [h]
  exact Or.inr (by rw [v.ord_div h hy]; exact sub_le_sub_right (v.val_of hx h) _)

def bounded (A : G₂ F) (n : ℤ) : Prop := ∀ i j, v.B n (A.val i j)
theorem min_exists (A : G₂ F) :
    ∃ n, v.bounded A n ∧ ∃ i j, A.val i j ≠ 0 ∧ v.ord (A.val i j) = n := by
  classical
  let s := Finset.univ.filter (fun z : I₂ × I₂ => A.val z.1 z.2 ≠ 0)
  have hn : s.Nonempty := by
    by_contra none
    have h : A.val = 0 := by
      ext i j
      by_contra hz
      exact none ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    apply det_ne A
    rw [det2, h, Matrix.det_zero]
  obtain ⟨⟨i,j⟩,hm,hle⟩ := Finset.exists_min_image s
    (fun z => v.ord (A.val z.1 z.2)) hn
  refine ⟨v.ord (A.val i j), ?_, i,j,(Finset.mem_filter.mp hm).2,rfl⟩
  intro k l
  by_cases h : A.val k l = 0
  · exact Or.inl h
  exact Or.inr (hle (k,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

def low (A : G₂ F) : ℤ := (v.min_exists A).choose
theorem lower (A : G₂ F) : v.bounded A (v.low A) := (v.min_exists A).choose_spec.1
theorem attained (A : G₂ F) :
    ∃ i j, A.val i j ≠ 0 ∧ v.ord (A.val i j) = v.low A := (v.min_exists A).choose_spec.2

theorem le_low {A : G₂ F} (h : v.bounded A n) : n ≤ v.low A := by
  obtain ⟨i,j,hn,he⟩ := v.attained A
  exact he ▸ v.val_of (h i j) hn

theorem low_eq {A : G₂ F} (h : v.bounded A n) (i j : I₂)
    (hn : A.val i j ≠ 0) (he : v.ord (A.val i j) = n) : v.low A = n :=
  le_antisymm ((v.val_of (v.lower A i j) hn).trans he.le) (v.le_low h)

theorem low_mul (A B : G₂ F) : v.low A + v.low B ≤ v.low (A*B) := by
  apply v.le_low
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact v.badd (v.bmul (v.lower A i 0) (v.lower B 0 j))
    (v.bmul (v.lower A i 1) (v.lower B 1 j))

theorem low_det (A : G₂ F) : v.low A + v.low A ≤ v.ord (det2 A) := by
  apply v.val_of _ (det_ne A)
  rw [det2, Matrix.det_fin_two]
  exact v.bsub (v.bmul (v.lower A 0 0) (v.lower A 1 1))
    (v.bmul (v.lower A 0 1) (v.lower A 1 0))

theorem low_inverse (A : G₂ F) : v.low A - v.ord (det2 A) ≤ v.low A⁻¹ := by
  apply v.le_low
  intro i j
  rw [GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  apply v.bdiv _ (det_ne A)
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact v.lower A 1 1
  · exact v.bneg (v.lower A 0 1)
  · exact v.bneg (v.lower A 1 0)
  · exact v.lower A 0 0

def disp (A : G₂ F) : ℕ := (v.ord (det2 A) - 2*v.low A).toNat
theorem disp_eq (A : G₂ F) : (v.disp A : ℤ) = v.ord (det2 A) - 2*v.low A := by
  have := v.low_det A
  unfold disp
  omega

theorem disp_mul (A B : G₂ F) : v.disp (A*B) ≤ v.disp A + v.disp B := by
  have h := v.disp_eq (A*B)
  rw [det_product, v.mul (det_ne A) (det_ne B)] at h
  have := v.low_mul A B
  have := v.disp_eq A
  have := v.disp_eq B
  omega

theorem disp_inv_le (A : G₂ F) : v.disp A⁻¹ ≤ v.disp A := by
  have h := v.disp_eq A⁻¹
  rw [det_inv, v.ord_inv (det_ne A)] at h
  have l := v.low_inverse A
  have := v.disp_eq A
  omega

@[simp] theorem disp_inv (A : G₂ F) : v.disp A⁻¹ = v.disp A :=
  le_antisymm (v.disp_inv_le A) (by simpa using v.disp_inv_le A⁻¹)

theorem integral_zero {A : G₂ F} (h : v.bounded A 0) (hd : v.ord (det2 A) = 0) :
    v.disp A = 0 := by
  have l := v.le_low h
  have d := v.disp_eq A
  omega

@[simp] theorem disp_one : v.disp 1 = 0 := by
  apply v.integral_zero _ (by simp)
  intro i j
  by_cases e : i = j <;> simp [e]

theorem left_zero {A : G₂ F} (h : v.disp A = 0) (B : G₂ F) :
    v.disp (A*B) = v.disp B := by
  have h₁ := v.disp_mul A B
  have h₂ := v.disp_mul A⁻¹ (A*B)
  rw [inv_mul_cancel_left, v.disp_inv] at h₂
  omega

theorem right_zero (A : G₂ F) {B : G₂ F} (h : v.disp B = 0) :
    v.disp (A*B) = v.disp A := by
  have h₁ := v.disp_mul A B
  have h₂ := v.disp_mul (A*B) B⁻¹
  rw [mul_inv_cancel_right, v.disp_inv] at h₂
  omega

def K : Subgroup (G₂ F) where
  carrier := {A | v.disp A = 0}
  one_mem' := v.disp_one
  mul_mem' := fun {_A B} h k => (v.left_zero h B).trans k
  inv_mem' := fun {A} h => (v.disp_inv A).trans h

@[simp] theorem mem_K {A : G₂ F} : A ∈ v.K ↔ v.disp A = 0 := Iff.rfl

end Discrete

def scale (u : Fˣ) : G₂ F := GeneralLinearGroup.scalar I₂ u

@[simp] theorem scale_val (u : Fˣ) (A : G₂ F) (i j : I₂) :
    (scale u * A).val i j = (u:F) * A.val i j := by
  rw [scale, Units.val_mul, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_mul]

theorem scale_comm (u : Fˣ) (A : G₂ F) : scale u * A = A * scale u :=
  GeneralLinearGroup.scalar_commute u A

@[simp] theorem det_scale (u : Fˣ) : det2 (scale u) = (u:F)^2 := by
  change (GeneralLinearGroup.det (GeneralLinearGroup.scalar I₂ u)).val = _
  rw [GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val]
  simp [I₂]

def sw (F : Type*) [Field F] : G₂ F :=
  GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two])

theorem sw_val : (sw F).val = !![0,1;1,0] := rfl

def diag (x : F) (h : x ≠ 0) : G₂ F :=
  GeneralLinearGroup.mkOfDetNeZero !![x,0;0,1] (by simp [Matrix.det_fin_two,h])

theorem diag_val {x : F} (h : x ≠ 0) : (diag x h).val = !![x,0;0,1] := rfl
@[simp] theorem det_diag {x : F} (h : x ≠ 0) : det2 (diag x h) = x := by
  simp [det2, diag_val, Matrix.det_fin_two]

namespace Discrete
variable (v : Discrete F)

def D (n : ℕ) := diag (v.π ^ n) (pow_ne_zero _ v.π_ne)
theorem D_val (n : ℕ) : (v.D n).val = !![v.π^n,0;0,1] := rfl
@[simp] theorem det_D (n : ℕ) : det2 (v.D n) = v.π^n := det_diag _

theorem norm_det (A : G₂ F) {i j : I₂} (h : A.val i j ≠ 0)
    (e : v.ord (A.val i j) = v.low A) :
    v.ord (det2 (scale (Units.mk0 _ h)⁻¹ * A)) = v.disp A := by
  rw [det_product, v.mul (det_ne _) (det_ne _), det_scale,
    Units.val_inv_eq_inv_val, Units.val_mk0, sq, v.mul (inv_ne_zero h) (inv_ne_zero h),
    v.ord_inv h, e, v.disp_eq]
  ring

theorem normalize (A : G₂ F) :
    ∃ u : Fˣ, v.bounded (scale u * A) 0 ∧
      v.ord (det2 (scale u * A)) = v.disp A ∧
      ∃ i j, (scale u * A).val i j = 1 := by
  obtain ⟨i,j,h,e⟩ := v.attained A
  refine ⟨(Units.mk0 _ h)⁻¹, ?_,v.norm_det A h e, i,j,?_⟩
  · intro k l
    rw [scale_val, Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm, ← div_eq_mul_inv]
    simpa only [e, sub_self] using v.bdiv (v.lower A k l) h
  · rw [scale_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ h]

@[simp] theorem disp_scale (u : Fˣ) : v.disp (scale u) = 0 := by
  have h : v.bounded (scale u) (v.ord u.val) := by
    intro i j
    rw [scale, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
    split
    · exact Or.inr le_rfl
    · exact v.b0 _
  have H := v.disp_eq (scale u)
  rw [det_scale, sq, v.mul u.ne_zero u.ne_zero] at H
  have := v.le_low h
  omega

theorem stabilizer (A : G₂ F) : A ∈ v.K ↔
    ∃ u : Fˣ, v.bounded (scale u * A) 0 ∧ v.ord (det2 (scale u * A)) = 0 := by
  constructor
  · intro ha
    obtain ⟨u,h,e,_⟩ := v.normalize A
    exact ⟨u,h,e.trans (by rw [v.mem_K.mp ha, Nat.cast_zero])⟩
  · rintro ⟨u,h,e⟩
    exact (v.left_zero (v.disp_scale u) A).symm.trans (v.integral_zero h e)

@[simp] theorem disp_sw : v.disp (sw F) = 0 := by
  apply v.integral_zero
  · intro i j
    rw [sw_val]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det2, sw_val, Matrix.det_fin_two]

@[simp] theorem disp_D (n : ℕ) : v.disp (v.D n) = n := by
  have low : v.low (v.D n) = 0 := by
    refine v.low_eq ?_ 1 1 (by simp [D_val]) (by simp [D_val])
    intro i j
    rw [D_val]
    fin_cases i <;> fin_cases j <;> simp [B]
  simp [disp, low]

#print axioms QV.BT.Discrete.disp_inv
#print axioms QV.BT.Discrete.stabilizer
end Discrete
end QV.BT
