import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-! Subnormal tests on preimages of cyclic groups.
Every element in the abelianization fibre of a lift of a generator is conjugate to it. -/
open Subgroup
open scoped commutatorElement
noncomputable section
namespace QV.Recovery
variable {G : Type*} [Group G]

theorem subnormal_all [Finite G] [Group.IsNilpotent G] (H : Subgroup G) :
    H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases h : H = ⊤
    · rw [h]
      exact IsSubnormal.top
    have hs := Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr h)
    exact .step H (normalizer H) hs.le (ih _ hs) normal_in_normalizer

variable (A : Subgroup G) [A.Normal] (g : G)

def SplitsAt : Prop := ∀ x : G, ∃ a ∈ A, ∃ n : ℤ, x = a*g^n

theorem diff_mem (a : A) : ⁅(a:G),g⁆ ∈ A := by
  rw [commutatorElement_def, show (a:G)*g*(a:G)⁻¹*g⁻¹ = (a:G)*(g*(a:G)⁻¹*g⁻¹) by group]
  exact A.mul_mem a.property (Subgroup.Normal.conj_mem inferInstance _ (A.inv_mem a.property) g)

variable (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
include hc in
theorem diff_mul (a b : A) : ⁅((a*b:A):G),g⁆ = ⁅(a:G),g⁆ * ⁅(b:G),g⁆ := by
  have he := (hc (a:G) a.property _ (diff_mem A g b)).eq
  rw [coe_mul, show ⁅(a:G)*(b:G),g⁆ = (a:G)*⁅(b:G),g⁆*(a:G)⁻¹*⁅(a:G),g⁆ by
      simp only [commutatorElement_def]; group, he,mul_inv_cancel_right]
  exact (hc _ (diff_mem A g b) _ (diff_mem A g a)).eq

def diffHom (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b) : A →* G where
  toFun a := ⁅(a:G),g⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := diff_mul A g hc

variable (hs : SplitsAt A g)
include hs in
theorem all_diff (x : G) : ⁅x,g⁆ ∈ (diffHom A g hc).range := by
  obtain ⟨a,ha,n,rfl⟩ := hs x
  refine ⟨⟨a,ha⟩,?_⟩
  change ⁅a,g⁆ = ⁅a*g^n,g⁆
  rw [commutatorElement_def,commutatorElement_def]
  group

include hs in
theorem normal_diff : (diffHom A g hc).range.Normal := by
  constructor
  rintro x ⟨a,rfl⟩ y
  have mh := (diffHom A g hc).range.mul_mem (all_diff A g hc hs (y*a))
    ((diffHom A g hc).range.inv_mem (all_diff A g hc hs y))
  convert mh using 1
  change y*⁅(a:G),g⁆*y⁻¹ = ⁅y*(a:G),g⁆*⁅y,g⁆⁻¹
  simp only [commutatorElement_def]
  group

include hs hc in
theorem derived_le : _root_.commutator G ≤ (diffHom A g hc).range := by
  let B := (diffHom A g hc).range
  let : B.Normal := normal_diff A g hc hs
  let π := QuotientGroup.mk' B
  have center (x : G) : Commute (π x) (π g) := by
    rw [← commutatorElement_eq_one_iff_commute,commutatorElement_def,← map_inv,← map_inv,
      ← map_mul,← map_mul,← map_mul]
    change ⁅x,g⁆ ∈ π.ker
    rw [QuotientGroup.ker_mk']
    exact all_diff A g hc hs x
  have pair (x y : G) : Commute (π x) (π y) := by
    obtain ⟨a,ha,n,rfl⟩ := hs x
    obtain ⟨b,hb,m,rfl⟩ := hs y
    rw [map_mul,map_mul,map_zpow,map_zpow]
    exact ((Commute.map (hc a ha b hb) π).mul_right ((center a).zpow_right m)).mul_left
      (((center b).symm.zpow_left n).mul_right ((Commute.refl (π g)).zpow_zpow n m))
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have he := commutatorElement_eq_one_iff_commute.mpr (pair x y)
  rw [commutatorElement_def,← map_inv,← map_inv,← map_mul,← map_mul,← map_mul] at he
  change ⁅x,y⁆ ∈ π.ker at he
  rw [QuotientGroup.ker_mk'] at he
  exact he

include hc hs in
theorem fibre {x : G} (he : Abelianization.of x = Abelianization.of g) :
    ∃ a : G, x = a*g*a⁻¹ := by
  have hm : x*g⁻¹ ∈ _root_.commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨a,ha⟩ := derived_le A g hc hs hm
  refine ⟨a,?_⟩
  change ⁅(a:G),g⁆ = x*g⁻¹ at ha
  rw [commutatorElement_def] at ha
  exact (mul_right_cancel ha).symm
end QV.Recovery
