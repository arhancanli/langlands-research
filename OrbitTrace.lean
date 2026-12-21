import OrbitEstimate

/-! Two consecutive trace tests imply compatibility everywhere on the orbit. -/
noncomputable section
open Finset

namespace QV.Orbit

def traceSeq (x y r : ℝ) (j : ℤ) := x * r ^ (-j) - y * r ^ j

theorem trace_rec {r : ℝ} (hr : r ≠ 0) (x y : ℝ) (j : ℤ) :
    traceSeq x y r (j+1) + traceSeq x y r (j-1) =
      (r + r⁻¹) * traceSeq x y r j := by
  unfold traceSeq
  rw [neg_add, neg_sub, show (1:ℤ) - j = -j + 1 by omega, zpow_add₀ hr, zpow_add₀ hr,
      zpow_add₀ hr, zpow_sub₀ hr, zpow_one, zpow_neg_one]
  ring

theorem trace_induction {u : ℤ → ℝ} {t : ℤ} {q : ℝ}
    (h : ∀ j, u (j+1) + u (j-1) = (t:ℝ) * u j)
    (h0 : ∃ k : ℤ, u 0 = k * q) (h1 : ∃ k : ℤ, u 1 = k * q) :
    ∀ j : ℤ, ∃ k : ℤ, u j = k * q := by
  let P := fun j : ℤ => ∃ k : ℤ, u j = k * q
  have hp : ∀ j : ℕ, P j ∧ P (j+1) := by
    intro j
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      obtain ⟨a,ha⟩ := ih.1
      obtain ⟨b,hb⟩ := ih.2
      refine ⟨t*b-a, ?_⟩
      have hj := h (j+1)
      rw [add_sub_cancel_right, ha, hb] at hj
      push_cast
      linarith
  have hm : ∀ j : ℕ, P (-↑j) ∧ P (-↑j+1) := by
    intro j
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      rw [Nat.cast_succ, neg_add, show -(1:ℤ) = -1 from rfl, ← sub_eq_add_neg, sub_add_cancel]
      refine ⟨?_, ih.1⟩
      obtain ⟨a,ha⟩ := ih.1
      obtain ⟨b,hb⟩ := ih.2
      refine ⟨t*a-b, ?_⟩
      have hj := h (-↑j)
      rw [ha, hb] at hj
      push_cast
      linarith
  intro j
  rcases le_total 0 j with h | h
  · exact Int.natAbs_of_nonneg h ▸ (hp j.natAbs).1
  · have he : -(j.natAbs:ℤ) = j := by omega
    exact he ▸ (hm j.natAbs).1

/-- Uniform error for a quadratic unit with integral trace, using just two
integer tests on the coefficient and its first unit translate. -/
theorem two_test_bound {x y r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hr : 0 < r) (hr' : r < 1)
    {n : ℕ} (hn : 0 < n) {t : ℤ} (ht : r + r⁻¹ = t)
    (h0 : ∃ k : ℤ, x - y = k * (2 * Real.pi))
    (h1 : ∃ k : ℤ, x * r⁻¹ - y * r = k * (2 * Real.pi)) :
    ‖(∑ a ∈ range n, e (angle x y r n a)) - n - ∑' j, jump x r j -
      ∑' j, jump x r j * jump x r (j - n)‖ ≤ |x*y| / r * tail r (2*n) := by
  refine real_quadratic_bound hx hy hr hr' hn ?_
  refine trace_induction (u := traceSeq x y r) (t := t) ?_ ?_ ?_
  · intro j
    rw [trace_rec hr.ne', ht]
  · simpa [traceSeq] using h0
  · simpa [traceSeq] using h1

end QV.Orbit
