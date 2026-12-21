import Mathlib.Data.Int.Basic

/-! Orders on the open real half of the critical strip. -/
namespace QV.Spin

def zetaOrder (z e v b w h u : ℤ) := z + e + 4*v + 4*b + 5*(w+h) + 6*u

variable {z e v b w h u r : ℤ}

theorem five_order (he : 0 ≤ e) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (hc : 0 ≤ w+h) (hp : 0 ≤ z+h)
    (hw : r ≤ w) (hext : r ≤ b+u) : 5*r ≤ zetaOrder z e v b w h u := by
  unfold zetaOrder
  omega

theorem five_order_ground (he : 0 ≤ e) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (hp : 0 ≤ h)
    (hw : r ≤ w) (hext : r ≤ b+u) : 9*r ≤ zetaOrder 0 e v b w h u := by
  unfold zetaOrder
  omega

theorem six_order (he : 0 ≤ e) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hext : r ≤ z+v+w+h) (hsym : r ≤ b+h+2*u) :
    4*r ≤ zetaOrder z e v b w h u ∧ (0 < r → 5 ≤ zetaOrder z e v b w h u) := by
  unfold zetaOrder
  omega

theorem exact_lower_bounds : zetaOrder 1 0 0 1 1 (-1) 0 = 5 ∧
    zetaOrder 0 0 0 1 1 0 0 = 9 ∧ zetaOrder 0 0 0 0 0 1 0 = 5 := by decide

end QV.Spin
