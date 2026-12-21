import Iwasawa
import Mathlib.Algebra.BigOperators.Finprod

/-! The convolution algebra in its coset-kernel model, with stabilizer volume one.
The algebra map to endomorphisms is proved bijective on finite radial kernels. -/
noncomputable section
open Module Finset
open scoped Classical
namespace QV.BT.Discrete.Digits
variable {F E : Type*} [Field F] [Field E] {v : Discrete F}
variable {ι : Type*} [Zero ι] [Fintype ι] (R : v.Digits ι)

abbrev H (E : Type*) [Field E] := R.geometry.spherical E
def kernel (T : R.H E) (y : v.Vertex) : E :=
  T.val (QV.Tree.Geometry.point E y) v.root

theorem coords (T : R.H E) :
    QV.Tree.Geometry.FiniteRows T.val ∧
      ∀ A : G₂ F, ∀ f : v.Vertex → E, ∀ x,
        T.val (fun y => f (A • y)) x = T.val f (A • x) :=
  (R.spherical_iff T.val).mp T.property

theorem compact (T : R.H E) : (Function.support (R.kernel T)).Finite := by
  obtain ⟨s,h⟩ := (R.coords T).1 v.root
  refine s.finite_toSet.subset ?_
  intro y hy
  by_contra hn
  have eq : T.val (QV.Tree.Geometry.point E y) v.root = 0 := by
    rw [h _ 0 (by
      intro z hz
      have en : z ≠ y := fun e => hn (e ▸ hz)
      simp [QV.Tree.Geometry.point,en]), map_zero]
    rfl
  exact hy eq

theorem matrix_entry (T : R.H E) (A : G₂ F) (x : v.Vertex) :
    T.val (QV.Tree.Geometry.point E x) (v.tag A) = R.kernel T (A⁻¹ • x) := by
  rw [← v.act_root, ← (R.coords T).2 A, kernel]
  have h : (fun y => QV.Tree.Geometry.point E x (A • y)) =
      QV.Tree.Geometry.point E (A⁻¹ • x) := by
    funext y
    simp [QV.Tree.Geometry.point, eq_inv_smul_iff]
  rw [h]

theorem kernel_injective : Function.Injective (R.kernel (E := E)) := by
  intro T U e
  apply Subtype.ext
  apply QV.Tree.Geometry.point_ext (R.coords T).1 (R.coords U).1
  intro x y
  obtain ⟨A,rfl⟩ := v.tag_surj x
  rw [R.matrix_entry, R.matrix_entry, e]

theorem kernel_radial (T : R.H E) (x y : v.Vertex) (h : v.dist v.root x = v.dist v.root y) :
    R.kernel T x = R.kernel T y :=
  R.geometry.radial v.moves R.transitive
    (R.geometry.necessary v.moves R.isometric T.property).2 v.root x v.root y h

theorem fixed (T : R.H E) (A : G₂ F) (ha : A ∈ v.K) (y : v.Vertex) :
    R.kernel T (A • y) = R.kernel T y := by
  have e : A • v.root = v.root := by
    rw [v.act_root, ← v.dist_zero, v.dist_symm, v.dist_root]
    exact ha
  apply R.kernel_radial
  conv_lhs => lhs; rw [← e]
  exact v.dist_act A _ _

theorem sphere_kernel (n : ℕ) (x : v.Vertex) :
    R.kernel (R.geometry.sphere E n) x = if v.dist v.root x = n then 1 else 0 := by
  change (∑ y ∈ R.sphere v.root n, QV.Tree.Geometry.point E x y) = _
  simp [QV.Tree.Geometry.point,R.mem_sphere]

theorem kernel_image (k : v.Vertex → E) :
    (∃ T : R.H E, R.kernel T = k) ↔
    (Function.support k).Finite ∧ ∀ A ∈ v.K, ∀ x, k (A • x) = k x := by
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨R.compact T,R.fixed T⟩
  rintro ⟨hf,hi⟩
  let D := hf.toFinset.image (v.dist v.root)
  let c : ℕ → E := fun n => k (v.axis n)
  let T : R.H E := ∑ n ∈ D, c n • R.geometry.sphere E n
  refine ⟨T, ?_⟩
  funext y
  have e : R.kernel T y = if v.dist v.root y ∈ D then c (v.dist v.root y) else 0 := by
    have e' : R.kernel T y = ∑ n ∈ D, c n * R.kernel (R.geometry.sphere E n) y := by
      simp [kernel,T,LinearMap.sum_apply,Finset.sum_apply]
    rw [e']
    simp [sphere_kernel]
  rw [e]
  split
  · obtain ⟨A,hA,hy⟩ := v.align v.root y _ rfl
    have hm : A ∈ v.K := by
      rw [v.mem_K, ← v.dist_root, ← v.act_root, hA, v.dist_zero]
    exact (hi A hm (v.axis (v.dist v.root y))).symm.trans (congrArg k hy)
  · rename_i hn
    symm
    by_contra h
    exact hn (mem_image.mpr ⟨y,hf.mem_toFinset.mpr h,rfl⟩)

theorem apply_root (T : R.H E) (f : v.Vertex → E) :
    T.val f v.root = ∑ᶠ y, R.kernel T y * f y := by
  obtain ⟨s,h⟩ := (R.coords T).1 v.root
  let g := ∑ y ∈ s, f y • QV.Tree.Geometry.point E y
  have hg : ∀ x ∈ s, f x = g x := by
    intro x hx
    simp [g, Finset.sum_apply, QV.Tree.Geometry.point, hx]
  have hs : Function.support (fun y => R.kernel T y * f y) ⊆ (s : Set v.Vertex) := by
    intro y hy
    by_contra hn
    have z : R.kernel T y = 0 := by
      rw [kernel, h _ 0 (by
        intro x hx
        have he : x ≠ y := fun e => hn (e ▸ hx)
        simp [QV.Tree.Geometry.point,he]), map_zero]
      rfl
    exact hy (by simp [z])
  rw [finsum_eq_sum_of_support_subset _ hs, h f g hg]
  simp [g,kernel,Finset.sum_apply,mul_comm]

theorem convolution (T U : R.H E) (x : v.Vertex) :
    R.kernel (T*U) x = ∑ᶠ y : v.Vertex, R.kernel T y * R.kernel U (y.out⁻¹ • x) := by
  change T.val (U.val (QV.Tree.Geometry.point E x)) v.root = _
  rw [R.apply_root]
  have e : ∀ y : v.Vertex, U.val (QV.Tree.Geometry.point E x) y =
      R.kernel U (y.out⁻¹ • x) := by
    intro y
    have h := R.matrix_entry U y.out x
    rw [show v.tag y.out = y from Quotient.out_eq y] at h
    exact h
  simp_rw [e]

#print axioms QV.BT.Discrete.Digits.kernel_image
#print axioms QV.BT.Discrete.Digits.convolution
end QV.BT.Discrete.Digits
