import Cartan

/-! Homothety classes of lattices as the quotient GL₂ / (Fˣ GL₂(O)).
The distance and all transitivity statements are proved from matrices. -/
noncomputable section
open scoped MatrixGroups
namespace QV.BT.Discrete
variable {F : Type*} [Field F] (v : Discrete F)

abbrev Vertex := G₂ F ⧸ v.K
def tag (A : G₂ F) : v.Vertex := QuotientGroup.mk A
def root : v.Vertex := v.tag 1
def axis (n : ℕ) : v.Vertex := v.tag (v.D n)
theorem tag_surj : Function.Surjective v.tag := QuotientGroup.mk_surjective
theorem tag_eq (A B : G₂ F) : v.tag A = v.tag B ↔ A⁻¹ * B ∈ v.K := QuotientGroup.eq
theorem tag_mul (A B : G₂ F) (h : B ∈ v.K) : v.tag (A*B) = v.tag A :=
  QuotientGroup.mk_mul_of_mem A h
theorem act (A B : G₂ F) : A • v.tag B = v.tag (A*B) := rfl
@[simp] theorem act_root (A : G₂ F) : A • v.root = v.tag A := by
  rw [root, act, mul_one]

@[simp] theorem scalar_trivial (u : Fˣ) (x : v.Vertex) : scale u • x = x := by
  obtain ⟨A, rfl⟩ := v.tag_surj x
  rw [v.act, scale_comm, v.tag_mul _ _ (v.disp_scale _)]

def dist (x y : v.Vertex) : ℕ := v.disp (x.out⁻¹*y.out)

@[simp] theorem dist_tag (A B : G₂ F) : v.dist (v.tag A) (v.tag B) = v.disp (A⁻¹*B) := by
  obtain ⟨s,hs⟩ := QuotientGroup.mk_out_eq_mul (s := v.K) A
  obtain ⟨t,ht⟩ := QuotientGroup.mk_out_eq_mul (s := v.K) B
  unfold dist tag
  rw [hs, ht, mul_inv_rev, ← mul_assoc, v.right_zero _ t.property, mul_assoc,
    v.left_zero (v.K.inv_mem s.property)]

@[simp] theorem dist_root (A : G₂ F) : v.dist v.root (v.tag A) = v.disp A := by
  rw [root, v.dist_tag, inv_one, one_mul]

@[simp] theorem axis_dist (n : ℕ) : v.dist v.root (v.axis n) = n := by
  rw [axis, v.dist_root, v.disp_D]

theorem dist_zero (x y : v.Vertex) : v.dist x y = 0 ↔ x = y := by
  obtain ⟨A,rfl⟩ := v.tag_surj x
  obtain ⟨B,rfl⟩ := v.tag_surj y
  rw [v.dist_tag, v.tag_eq, v.mem_K]

theorem dist_symm (x y : v.Vertex) : v.dist x y = v.dist y x := by
  unfold dist
  rw [← v.disp_inv (x.out⁻¹ * y.out), mul_inv_rev, inv_inv]

theorem dist_triangle (x y z : v.Vertex) : v.dist x z ≤ v.dist x y + v.dist y z := by
  have h := v.disp_mul (x.out⁻¹*y.out) (y.out⁻¹*z.out)
  rw [mul_assoc, mul_inv_cancel_left] at h
  exact h

@[simp] theorem dist_act (A : G₂ F) (x y : v.Vertex) :
    v.dist (A • x) (A • y) = v.dist x y := by
  obtain ⟨B,rfl⟩ := v.tag_surj x
  obtain ⟨C,rfl⟩ := v.tag_surj y
  rw [v.act, v.act, v.dist_tag, v.dist_tag, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem align (x y : v.Vertex) (n : ℕ) (h : v.dist x y = n) :
    ∃ A : G₂ F, A • v.root = x ∧ A • v.axis n = y := by
  obtain ⟨B,rfl⟩ := v.tag_surj x
  obtain ⟨C,rfl⟩ := v.tag_surj y
  rw [v.dist_tag] at h
  obtain ⟨s,t,hs,ht,e⟩ := v.cartan (B⁻¹*C)
  rw [h] at e
  refine ⟨B*s, ?_, ?_⟩
  · rw [v.act_root, v.tag_mul B s hs]
  · rw [axis, v.act, ← v.tag_mul (B*s*v.D n) t ht]
    congr 1
    calc
      B*s*v.D n*t = B*(s*v.D n*t) := by group
      _ = C := by rw [← e, mul_inv_cancel_left]

theorem pairs (x y z w : v.Vertex) (h : v.dist x y = v.dist z w) :
    ∃ A : G₂ F, A • x = z ∧ A • y = w := by
  obtain ⟨A,hA,hA'⟩ := v.align x y _ h
  obtain ⟨B,hB,hB'⟩ := v.align z w _ rfl
  refine ⟨B*A⁻¹, ?_, ?_⟩
  · rw [mul_smul, ← hA, inv_smul_smul, hB]
  · rw [mul_smul, ← hA', inv_smul_smul, hB']

theorem adj_dist (A B : G₂ F) (u : Fˣ) :
    v.dist (v.tag A) (v.tag B) = v.disp (scale u * A⁻¹ * B) := by
  rw [mul_assoc, v.left_zero (v.disp_scale u), v.dist_tag]

#print axioms QV.BT.Discrete.pairs
end QV.BT.Discrete
