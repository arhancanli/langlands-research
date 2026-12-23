import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Nodup

noncomputable section
namespace QV.Cubic

/-- The only possible collision of pair sums of a regular four
comes from the outer and inner pairs. -/
theorem collision (a b c d : ℤ) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    [a+b,a+c,a+d,b+c,b+d,c+d].Nodup ↔ a+d ≠ b+c := by
  simp [List.nodup_cons]
  omega

theorem symmetric (a b c d : ℤ) :
    a+d=b+c ↔ b-a=d-c := by omega

theorem reflected (w a b c d : ℤ) :
    (w-d)+(w-a)=(w-c)+(w-b) ↔ a+d=b+c := by omega

theorem odd_total (a b c d : ℤ) (h : (a+b+c+d)%2=1) :
    a+d ≠ b+c := by omega

theorem same_center (a b c d : ℤ) (h : a+d=b+c) :
    2*(a+d) = a+b+c+d ∧ 2*(b+c) = a+b+c+d := by omega

theorem forbidden_complement (a b c d u v : ℤ)
    (sum : a+b+c+d+u+v=3*(u+v)) (h : a+d=b+c) :
    a+d=u+v ∧ b+c=u+v := by omega

/-- For a known determinant sum s, the opposite-pair condition is
equivalent to the four entries left after a pair is removed being reciprocal
about their own midpoint. -/
theorem centered_test (a b c d u v t s : ℤ)
    (hs : u+v=s) (ht : a+b+c+d+u+v=t) :
    a+d=b+c ↔ 2*(a+d)=t-s ∧ 2*(b+c)=t-s := by omega

end QV.Cubic
