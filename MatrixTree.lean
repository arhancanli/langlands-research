import Branches
import Action

/-! Verification of the hypotheses of the spherical algebra theorem on
the actual matrix quotient. A nonzero slope and infinity point away from the axis. -/
noncomputable section
namespace QV.BT.Discrete
variable {F : Type*} [Field F] (v : Discrete F)

theorem D_step (n : ℕ) : v.D 1 * v.D n = v.D (n+1) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, D_val, D_val, D_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

theorem north_step (n : ℕ) : v.dist (v.tag v.north) (v.axis n) = n+1 := by
  have e : adj v.north = v.D 1 := by
    apply Units.ext
    rw [adj_val, Matrix.adjugate_fin_two, north_val, D_val]
    simp
  rw [axis, v.dist_adj, e, v.D_step, v.disp_D]

namespace Digits
variable {v} {ι : Type*} [Zero ι] (R : v.Digits ι)

theorem first_axis : R.ray (some 0) = v.axis 1 := by
  have e : v.branch (R.rep 0) = v.D 1 := by
    apply Units.ext
    rw [branch_val, D_val, R.zero, pow_one]
  rw [ray, e, axis]

theorem along (m : ℕ) : v.dist (R.ray (some 0)) (v.axis (m+1)) = m := by
  rw [R.first_axis, axis, axis, v.dist_tag, ← v.D_step m, inv_mul_cancel_left, v.disp_D]

theorem away (m : ℕ) (i : Option ι) (hi : i ≠ some 0) :
    v.dist (R.ray i) (v.axis (m+1)) = m+2 := by
  cases i with
  | none => exact v.north_step (m+1)
  | some j =>
    have hj : j ≠ 0 := fun e => hi (congrArg some e)
    obtain ⟨hne,hv⟩ := R.nz j hj
    let A := adj (v.branch (R.rep j)) * v.D (m+1)
    have mat : A.val = !![v.π^(m+1),-R.rep j;0,v.π] := by
      dsimp only [A]
      rw [Units.val_mul, adj_val, Matrix.adjugate_fin_two, branch_val, D_val]
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have l : v.low A = 0 := by
      refine v.low_eq ?_ 0 1 (by simp [mat,hne]) (by simp [mat,hv])
      intro k r
      rw [mat]
      fin_cases k <;> fin_cases r
      · exact Or.inr ((Nat.cast_nonneg (m+1) : (0 : ℤ) ≤ ↑(m+1 : ℕ)).trans (v.ord_pow (m+1)).ge)
      · exact v.bneg (R.integral j)
      · exact v.b0 _
      · exact v.weaken v.bπ (by decide)
    have d := v.disp_eq A
    rw [l] at d
    have o : v.ord (det2 A) = m + 2 := by
      dsimp only [A]
      rw [det_product, v.mul (det_ne _) (det_ne _), adj_det, branch_det, det_D,
        v.uniform, v.ord_pow, Nat.cast_add, Nat.cast_one]
      omega
    rw [ray, axis, v.dist_adj]
    change v.disp A = _
    omega

include R in
theorem inward (x y : v.Vertex) (m : ℕ) (h : v.dist x y = m+1) :
    ∃ u, v.dist x u = 1 ∧ v.dist u y = m ∧
      ∀ z, v.dist x z = 1 → z ≠ u → v.dist z y = m+2 := by
  obtain ⟨A,rfl,rfl⟩ := v.align x y _ h
  refine ⟨A • R.ray (some 0), ?_, ?_, ?_⟩
  · rw [v.dist_act, R.radius]
  · rw [v.dist_act, R.along]
  · intro z hz hn
    have h' : v.dist v.root (A⁻¹ • z) = 1 := by
      rw [← v.dist_act A, smul_inv_smul, hz]
    obtain ⟨i,hi⟩ := R.covers _ h'
    have e : A • R.ray i = z := by rw [hi, smul_inv_smul]
    have ne : i ≠ some 0 := fun w => hn (by rw [← e,w])
    rw [← e, v.dist_act, R.away m i ne]

variable [Fintype ι]
open scoped Classical
open Finset

def near (x : v.Vertex) : Finset v.Vertex :=
  univ.image (fun i => x.out • R.ray i)

theorem out_root (x : v.Vertex) : x.out • v.root = x := by
  rw [v.act_root]
  exact Quotient.out_eq x

theorem mem_near (x y : v.Vertex) : y ∈ R.near x ↔ v.dist x y = 1 := by
  rw [near, mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    conv_lhs => lhs; rw [← out_root x]
    rw [v.dist_act, R.radius]
  · intro h
    have hh : v.dist v.root (x.out⁻¹ • y) = 1 := by
      rw [← v.dist_act x.out, out_root, smul_inv_smul, h]
    obtain ⟨i,e⟩ := R.covers _ hh
    exact ⟨i, mem_univ _, by rw [e,smul_inv_smul]⟩

theorem count_near (x : v.Vertex) : (R.near x).card = Fintype.card ι + 1 := by
  have hi : Function.Injective (fun i => x.out • R.ray i) := by
    intro i j h
    apply R.injective
    exact (MulAction.toPerm x.out).injective h
  rw [near, card_image_of_injective _ hi, card_univ, Fintype.card_option]

def walks (x : v.Vertex) : ℕ → Finset v.Vertex
  | 0 => {x}
  | n+1 => (walks x n).biUnion R.near

theorem reach (x y : v.Vertex) (n : ℕ) (h : v.dist x y = n) : y ∈ R.walks x n := by
  induction n generalizing y with
  | zero =>
    rw [walks, mem_singleton]
    exact ((v.dist_zero _ _).mp h).symm
  | succ n ih =>
    obtain ⟨u,h1,hu,_⟩ := R.inward y x n ((v.dist_symm _ _).trans h)
    rw [walks]
    exact mem_biUnion.mpr ⟨u, ih u ((v.dist_symm _ _).trans hu),
      (R.mem_near _ _).mpr ((v.dist_symm _ _).trans h1)⟩

def sphere (x : v.Vertex) (n : ℕ) := (R.walks x n).filter (fun y => v.dist x y = n)

theorem mem_sphere (x y : v.Vertex) (n : ℕ) : y ∈ R.sphere x n ↔ v.dist x y = n :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨R.reach x y n h,h⟩⟩

/-- The hypotheses of the tree calculation now follow from the valued field. -/
def geometry : QV.Tree.Geometry v.Vertex (Fintype.card ι) where
  d := v.dist
  zero := v.dist_zero
  S := R.sphere
  mem := R.mem_sphere
  degree x := by
    have e : R.sphere x 1 = R.near x := by ext y; rw [R.mem_sphere, R.mem_near]
    rw [e, R.count_near]
  inward x y n h := by
    obtain ⟨u,h1,hu,ho⟩ := R.inward x y n h
    exact ⟨u, (R.mem_sphere _ _ _).mpr h1,hu, fun z hz => ho z ((R.mem_sphere _ _ _).mp hz)⟩
  symm := v.dist_symm

end Digits
end QV.BT.Discrete

namespace QV.BT.Discrete
variable {F : Type*} [Field F] (v : Discrete F)
def moves : Set (Equiv.Perm v.Vertex) :=
  Set.range (fun A : G₂ F => (MulAction.toPerm A : Equiv.Perm v.Vertex))

namespace Digits
variable {v} {ι : Type*} [Zero ι] [Fintype ι] (R : v.Digits ι)

theorem isometric : R.geometry.Preserves v.moves := by
  rintro _ ⟨A,rfl⟩ x y
  exact v.dist_act A x y

theorem transitive : R.geometry.PairTransitive v.moves := by
  intro x y z w h
  obtain ⟨A,hx,hy⟩ := v.pairs x y z w h
  exact ⟨MulAction.toPerm A,⟨A,rfl⟩,hx,hy⟩

theorem spherical_iff {E : Type*} [Field E] (T : Module.End E (v.Vertex → E)) :
    T ∈ R.geometry.spherical E ↔ QV.Tree.Geometry.FiniteRows T ∧
      ∀ A : G₂ F, ∀ f : v.Vertex → E, ∀ x, T (fun y => f (A • y)) x = T f (A • x) := by
  rw [R.geometry.characterization v.moves R.isometric R.transitive]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h A => h _ ⟨A,rfl⟩
  · rintro h _ ⟨A,rfl⟩
    exact h A

#print axioms QV.BT.Discrete.Digits.spherical_iff
end Digits
end QV.BT.Discrete
