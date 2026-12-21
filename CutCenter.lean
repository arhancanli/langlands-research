import CutAlign
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Nat.ModEq

/-! Forming a fixed point near a given vector and aligning the minimizing balls. -/
namespace QV.Cut
variable {G X : Type*} [Group G] [Fintype G] [AddCommGroup X] [DistribMulAction G X]

theorem fixed_average (U : AddSubgroup X) (x : X)
    (hu : ∀ a : G, a • x - x ∈ U)
    (b : ℕ) (hb : (b * Fintype.card G) • x = x) :
    ∃ c : X, c-x ∈ U ∧ ∀ a : G, a • c=c := by
  refine ⟨b • ∑ a : G, a • x, ?_,?_⟩
  · have h := U.sum_mem (t:=Finset.univ) (f:=fun a : G => a • x - x) (fun a _ => hu a)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ] at h
    have hn := U.nsmul_mem h b
    rw [nsmul_sub,← mul_nsmul,mul_comm (Fintype.card G),hb] at hn
    exact hn
  · intro a
    rw [smul_comm a b,Finset.smul_sum]
    congr 1
    simp_rw [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun v => v • x)

theorem fixed_coprime (U : AddSubgroup X) (x : X)
    (hu : ∀ a : G, a • x - x ∈ U)
    {w : ℕ} (hw : 2 ≤ w) (ht : w • x = 0) (hc : w.Coprime (Fintype.card G)) :
    ∃ c : X, c-x ∈ U ∧ ∀ a : G, a • c=c := by
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hw
  apply fixed_average U x hu b
  have he := Nat.mod_add_div (Fintype.card G*b) w
  rw [hb] at he
  rw [mul_comm,← he,add_nsmul,one_nsmul,mul_nsmul,ht,nsmul_zero,add_zero]

end QV.Cut

namespace QV.Cut.OrbitDistance
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
variable (M : QV.Cut.OrbitDistance G X) (A : X → Prop)

omit [Fintype G] in
theorem whole_orbit (hc : ∀ (g : G) y, A y → A (g • y))
    {x c : X} (h : ∀ y, A y → M.δ x c ≤ M.δ x y)
    {z : X} (hz : A z) (g : G) : M.δ x c ≤ M.δ (g • x) z := by
  rw [← M.inv g⁻¹ (g • x) z,inv_smul_smul]
  exact h _ (hc _ _ hz)

theorem nearest_allowed (hc : ∀ (g : G) y, A y → A (g • y))
    (x y c z : X) (ha : A c) (hb : A z)
    (hx : ∀ a, A a → M.δ x c ≤ M.δ x a)
    (hy : ∀ a, A a → M.δ y z ≤ M.δ y a)
    (he : ∀ a, A a → M.total x a = M.total y a) :
    M.δ x c = M.δ y z ∧ ∃ a : G, M.δ (a • x) y ≤ M.δ x c :=
  M.align x y c z _ _ le_rfl le_rfl
    (M.whole_orbit A hc hx ha) (M.whole_orbit A hc hx hb)
    (M.whole_orbit A hc hy ha) (M.whole_orbit A hc hy hb)
    (he c ha) (he z hb)

end QV.Cut.OrbitDistance
