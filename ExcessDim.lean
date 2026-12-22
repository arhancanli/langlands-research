import ExcessTail

noncomputable section
namespace QV.Excess

/- At the principal point a weight h on the positive orbit
contributes 2h-1 to the Euler coefficient. The worst negative
contribution is the sum of the same numbers on the roots. -/

theorem principal_bound {a n e : List ℕ} (w : TailDefect a n e)
    (same : a.sum = n.sum) (g : ℕ) :
    (2*mass n + a.sum)*g + 2*e.sum*g ≤ (2*mass a + n.sum)*g := by
  rw [← Nat.add_mul]
  have h := mass_lower w same
  exact Nat.mul_le_mul_right g (by omega)

theorem principal_strict {a n e : List ℕ} (w : TailDefect a n e)
    (same : a.sum = n.sum) {g : ℕ} (hg : g > 0)
    (loss : 0 < e.sum) :
    (2*mass n + a.sum)*g < (2*mass a + n.sum)*g := by
  have := principal_bound w same g
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) loss) hg
  omega

/- At the highest long root one positive coordinate has weight
two. The radial direction contributes minus one. -/
theorem highest_bound {a n e : List ℕ} (w : TailDefect a n e)
    (same : a.sum = n.sum) (degrees : mass n = n.sum + 1)
    (g : ℕ) :
    (a.sum + 1)*g + e.sum*g ≤ mass a*g := by
  rw [← Nat.add_mul]
  have h := mass_lower w same
  exact Nat.mul_le_mul_right g (by omega)

theorem highest_strict {a n e : List ℕ} (w : TailDefect a n e)
    (same : a.sum = n.sum) (degrees : mass n = n.sum + 1)
    {g : ℕ} (hg : 0 < g) (ker : 2 ≤ e.sum) :
    (a.sum + 1)*g < mass a*g := by
  have := highest_bound w same degrees g
  have pos := Nat.mul_pos (show 0 < e.sum by omega) hg
  omega

theorem chart_intersection (base rel inside extra inter : ℕ)
    (stack : base + extra ≤ inside)
    (krull : inside + rel ≤ inter + (base + rel)) :
    extra ≤ inter := by
  omega

theorem fail_isolated (base rel inside extra : ℕ)
    (stack : base + extra ≤ inside) (live : extra > 0)
    (krull : inside + rel ≤ 0 + (base + rel)) : False := by
  have := chart_intersection base rel inside extra 0 stack krull
  omega

end QV.Excess
