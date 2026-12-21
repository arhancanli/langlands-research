import MatrixTree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! Faithful action of Mathlib's projective linear group on the matrix tree. -/
noncomputable section
namespace QV.BT
variable {F : Type*} [Field F]

abbrev P₂ (F : Type*) [Field F] := Matrix.ProjGenLinGroup I₂ F

def shear (x : F) : G₂ F := Matrix.GeneralLinearGroup.mkOfDetNeZero
  !![1,x;0,1] (by simp [Matrix.det_fin_two])
theorem shear_val (x : F) : (shear x).val = !![1,x;0,1] := rfl

namespace Discrete
variable (v : Discrete F)

theorem upper_zero (A : G₂ F) (h : ∀ x : v.Vertex, A • x = x) : A.val 0 1 = 0 := by
  by_contra hn
  let n := (2*v.ord (A.val 0 1) - v.ord (det2 A)).toNat + 1
  let B := adj (v.D n) * (A * v.D n)
  have hB : v.disp B = 0 := by
    rw [show B = adj (v.D n) * (A * v.D n) from rfl, ← v.dist_adj, v.dist_zero]
    exact (h (v.axis n)).symm
  have e : B.val 0 1 = A.val 0 1 := by
    dsimp only [B]
    rw [Units.val_mul, adj_val, Units.val_mul, Matrix.adjugate_fin_two, D_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have l := v.lower B 0 1
  rw [e] at l
  have hh := v.val_of l hn
  have d := v.disp_eq B
  rw [hB] at d
  have o : v.ord (det2 B) = n + (v.ord (det2 A) + n) := by
    dsimp only [B]
    rw [det_product, v.mul (det_ne _) (det_ne _), adj_det,
      det_product, v.mul (det_ne _) (det_ne _), v.det_D, v.ord_pow]
  have big : 2*v.ord (A.val 0 1) - v.ord (det2 A) < (n : ℤ) := by
    dsimp only [n]
    omega
  omega

theorem conjugate_fixed (A U : G₂ F) (h : ∀ x : v.Vertex, A • x = x) :
    ∀ x : v.Vertex, (adj U * (A*U)) • x = x := by
  intro x
  rw [adj, mul_smul, mul_smul, mul_smul, h, inv_smul_smul, v.scalar_trivial]

theorem action_kernel (A : G₂ F) :
    (∀ x : v.Vertex, A • x = x) ↔ A ∈ Subgroup.center (G₂ F) := by
  constructor
  · intro h
    have h01 := v.upper_zero A h
    have h10 : A.val 1 0 = 0 := by
      have e := v.upper_zero _ (v.conjugate_fixed A (sw F) h)
      rw [Units.val_mul, adj_val, Units.val_mul, Matrix.adjugate_fin_two, sw_val] at e
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using e
    have hd : A.val 0 0 = A.val 1 1 := by
      have e := v.upper_zero _ (v.conjugate_fixed A (shear 1) h)
      rw [Units.val_mul, adj_val, Units.val_mul, Matrix.adjugate_fin_two, shear_val] at e
      apply sub_eq_zero.mp
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h01, h10,
        sub_eq_add_neg] using e
    apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    refine ⟨A.val 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01,h10,hd]
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rintro ⟨u,rfl⟩
    exact v.scalar_trivial u

def permutation : G₂ F →* Equiv.Perm v.Vertex where
  toFun A := MulAction.toPerm A
  map_one' := by ext x; exact one_smul (G₂ F) x
  map_mul' A B := by ext x; exact mul_smul A B x

def project : P₂ F →* Equiv.Perm v.Vertex :=
  Matrix.ProjGenLinGroup.lift v.permutation (by
    apply MonoidHom.ext
    intro u
    apply Equiv.ext
    intro x
    exact v.scalar_trivial u x)

theorem project_apply (A : G₂ F) (x : v.Vertex) :
    v.project (Matrix.ProjGenLinGroup.mk A) x = A • x := rfl

theorem faithful : Function.Injective v.project := by
  intro a b h
  obtain ⟨A,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective a
  obtain ⟨B,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective b
  have hc : A⁻¹*B ∈ Subgroup.center (G₂ F) := by
    apply (v.action_kernel _).mp
    intro x
    have e : A • x = B • x := DFunLike.congr_fun h x
    rw [mul_smul, ← e,inv_smul_smul]
  have e := Matrix.ProjGenLinGroup.mk_eq_one.mpr hc
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  exact e

theorem project_image : Set.range v.project = v.moves := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨A,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective a
    exact ⟨A,rfl⟩
  · rintro ⟨A,rfl⟩
    exact ⟨Matrix.ProjGenLinGroup.mk A, rfl⟩

variable {v} {ι : Type*} [Zero ι] [Fintype ι] (R : v.Digits ι)
theorem Digits.projective_iff {E : Type*} [Field E] (T : Module.End E (v.Vertex → E)) :
    T ∈ R.geometry.spherical E ↔ QV.Tree.Geometry.FiniteRows T ∧
      QV.Tree.Geometry.Commutes (Set.range v.project) T := by
  rw [v.project_image]
  exact R.geometry.characterization (K := E) v.moves R.isometric R.transitive T

#print axioms QV.BT.Discrete.faithful
#print axioms QV.BT.Discrete.Digits.projective_iff
end Discrete
end QV.BT
