import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp

/-! The stabilizer weight in the restriction map, even when a
positive-dimensional family has nontrivial generic self twists. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace QV.TypeA

variable {S I V : Type*} [Group S] [Fintype S] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : S →* Module.End ℂ V)

def orbitSum (u : I → V) := ∑ i, ∑ s, T s (u i)
def root (S : Type*) [Fintype S] : ℂ := Real.sqrt (Fintype.card S : ℝ)
def fold (u : I → V) := (root S)⁻¹ • orbitSum T u

theorem root_mul (S : Type*) [Fintype S] : root S * root S = Fintype.card S := by
  rw [root, ← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem root_ne (S : Type*) [Group S] [Fintype S] : root S ≠ 0 := by
  have h : root S * root S ≠ 0 := by rw [root_mul]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact left_ne_zero_of_mul h

theorem orbitSum_invariant (u : I → V) (s : S) :
    T s (orbitSum T u) = orbitSum T u := by
  simp only [orbitSum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => ?_
  change _ = T (s*t) _
  rw [map_mul,Module.End.mul_apply]

theorem fold_invariant (u : I → V) (s : S) :
    T s (fold T u) = fold T u := by rw [fold,map_smul,orbitSum_invariant]

theorem fold_image (i : I) {v : V} (hv : ∀ s : S, T s v = v) :
    ∃ u : I → V, fold T u = v := by
  classical
  refine ⟨fun j => if j = i then (root S)⁻¹ • v else 0,?_⟩
  rw [fold,orbitSum,Finset.sum_eq_single i]
  · simp only [ite_true,map_smul,hv,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,← root_mul]
    rw [mul_assoc, mul_inv_cancel₀ (root_ne S),mul_one,
      inv_mul_cancel₀ (root_ne S),one_smul]
  · intro j _ hj
    simp [hj]
  · simp

variable {T}
theorem orbit_inner (hu : ∀ s : S, ∀ x y : V, ⟪T s x,T s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (u v : I → V) (i : I) (s : S) :
    ⟪T s (u i),orbitSum T v⟫_ℂ = ⟪u i,orbitSum T v⟫_ℂ := by
  simpa only [orbitSum_invariant] using hu s (u i) (orbitSum T v)

theorem orbit_sum_gram (hu : ∀ s : S, ∀ x y : V, ⟪T s x,T s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (u v : I → V) :
    ⟪orbitSum T u,orbitSum T v⟫_ℂ =
    (Fintype.card S : ℂ) * ∑ i, ∑ j, ∑ s : S, ⟪u i,T s (v j)⟫_ℂ := by
  conv_lhs => lhs; unfold orbitSum
  simp_rw [sum_inner,orbit_inner hu,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum]
  simp only [orbitSum,inner_sum]

theorem fold_gram (hu : ∀ s : S, ∀ x y : V, ⟪T s x,T s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (u v : I → V) :
    ⟪fold T u,fold T v⟫_ℂ = ∑ i, ∑ j, ∑ s : S, ⟪u i,T s (v j)⟫_ℂ := by
  have h : (starRingEnd ℂ) (root S) = root S := by simp [root]
  rw [fold,fold,inner_smul_left,inner_smul_right,map_inv₀,h,orbit_sum_gram hu,
    ← root_mul,← mul_assoc,← mul_assoc,← mul_inv,inv_mul_cancel₀ (mul_ne_zero (root_ne S) (root_ne S)),one_mul]

end QV.TypeA
