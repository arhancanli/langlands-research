import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Defs

noncomputable section
namespace QV.Sixfold

/-- The two adjoints have disjoint nonzero jumps if their binary parents
have equal determinant and disjoint jumps. -/
theorem disjoint_gaps (a b c d : ℤ) (hab : a<b) (hcd : c<d)
    (hs : a+b=c+d) (hd : a≠c) :
    [b-a,a-b,d-c,c-d,0].Nodup := by
  simp [List.nodup_cons]
  omega

theorem gap_obstruction (a b c d e f w : ℤ)
    (hs : a+b=c+d) (hd : a≠c)
    (hswap : e=w-d ∧ f=w-c) (hpar : f-e=b-a) : False := by omega

theorem centered_tensor (a b c d : ℤ) (hs : a+b=c+d) :
    a+c-(a+b) = -(b+d-(a+b)) ∧
    a+d-(a+b) = -(b+c-(a+b)) := by omega

theorem adjoint_tensor (a b c d : ℤ) (hs : a+b=c+d) :
    let x := a+c-(a+b)
    let y := a+d-(a+b)
    x+y = a-b ∧ x-y = c-d ∧ -x+y = d-c ∧ -x-y = b-a := by
  dsimp
  omega

theorem ternary_partition (s : List ℕ) (h : s.sum = 6) (hs : ∀ i ∈ s, 3 ≤ i)
    (hu : s ≠ [6]) : s = [3,3] := by
  cases s with
  | nil => simp at h
  | cons a s =>
    cases s with
    | nil => simp at h; exact (hu (by rw [h])).elim
    | cons b s =>
      cases s with
      | nil =>
        simp at h hs
        rw [show a=3 by omega, show b=3 by omega]
      | cons c s =>
        simp at h hs
        omega

theorem reciprocal_weight (k : ℤ) (hk : k ≠ 0) :
    [-k,0,k].Nodup ∧ [-k,k].Nodup := by
  simp [List.nodup_cons]
  omega

end QV.Sixfold
