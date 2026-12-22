import Mathlib.Order.Basic

noncomputable section
namespace QV.Tiled

/-! Strict inequality of polygon ordinates. In the two summands,
lower counts at the two embeddings cannot give the same minimum.
Newton minimization and weak admissibility supply the inputs. -/
theorem distinct_counts (d h : ℕ) (hd : 0 < d) (ht : d < 2*h) :
    max 0 (d-h) < min d h := by omega

theorem endpoints (d h i : ℕ) (tot : d ≤ 2*h)
    (first : i = min d h) (second : i = max 0 (d-h)) :
    d = 0 ∨ d = 2*h := by omega

theorem contact_slack (d h i j : ℕ)
    (hd : 0 < d) (ht : d < 2*h) (one : i = min d h) (two : j = max 0 (d-h)) :
    j < i := by omega

theorem strict_average {R : Type*} [LinearOrder R] (N low H : R)
    (d h i : ℕ) (hd : 0 < d) (ht : d < 2*h)
    (weak : low ≤ N) (bound : H ≤ low)
    (first : H = low → i = min d h)
    (second : H = low → i = max 0 (d-h)) : H < N := by
  refine lt_of_lt_of_le (lt_of_le_of_ne bound ?_) weak
  intro he
  have := distinct_counts d h hd ht
  rw [← first he, ← second he] at this
  exact Nat.lt_irrefl _ this

theorem fermat_slack (d m : ℕ) (hd : 0 < d) (hm : d < m) :
    d*(d-1) < d*(m-1) := Nat.mul_lt_mul_of_pos_left (by omega) hd

end QV.Tiled
