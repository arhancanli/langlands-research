import DensityDetector

/-! Quadratic norm pullback and the shortfall in the unweighted transition. -/
noncomputable section
namespace QV.Density
variable {a d t : ℝ}

theorem quadratic_threshold (hd : 0 ≤ d) (hb : d ≤ 5/6) :
    2*rate d (longLen d) < 1 ↔ 15 < 6*d^2 + 20*d := by
  have hp : 0 < 5 - 2*d^2 := by nlinarith
  unfold rate longLen
  field_simp
  constructor <;> intro h <;> linarith

theorem strict_gain (hd : 0 < d) (ht : 1 < t) :
    rate d t < 1-2*d/3 := by
  unfold rate; nlinarith

theorem short_gain (ha : 1 ≤ a) (hd : 0 < d) (hb : d ≤ 2/3) :
    rate d (shortLen a d) ≤ 1-2*d/3-2*d^2/15 := by
  have hu := (short_identity ha hd.le hb).1
  unfold rate
  nlinarith only [mul_le_mul_of_nonneg_left hu hd.le]

theorem long_gain (hd : 0 < d) (hb : d ≤ 5/6) :
    rate d (longLen d) < 1-2*d/3 := by
  obtain ⟨ht,he⟩ := long_identity hd.le hb
  have ht' : 0 < longLen d := by linarith
  apply strict_gain hd
  linarith [show 0 < d*(d*longLen d/3) by positivity]

theorem samples :
    rate (1/2) (shortLen 1 (1/2)) = 18/29 ∧
    rate (3/5) (shortLen 1 (3/5)) = 9/17 ∧
    2*rate (2/3) (longLen (2/3)) = 34/37 ∧
    2*rate (11/15) (longLen (11/15)) = 666/883 := by
  norm_num [shortLen,longLen,rate]

/-- A moving power of the height is allowed on the quadratic base. -/
theorem height_margin {A : ℝ} (ha : 0 < A)
    (hd : 0 ≤ d) (hb : d ≤ 5/6) (hc : 15 < 6*d^2 + 20*d) :
    ∃ ε : ℝ, 0 < ε ∧ 2*(rate d (longLen d)+ε) + A*ε < 1-ε := by
  let gap := 1 - 2*rate d (longLen d)
  have hg : 0 < gap := sub_pos.mpr ((quadratic_threshold hd hb).mpr hc)
  refine ⟨gap/(A+4), by positivity, ?_⟩
  have h : gap/(A+4)*(A+4) = gap := div_mul_cancel₀ gap (by positivity)
  have he : 0 < gap/(A+4) := by positivity
  unfold gap at *
  linarith

theorem residue_norm (q f m ei : ℕ) (h : q = 6*m+1)
    (he : ei * (q-1) = q^f-1) :
    (q^f-1)/6 = ei * ((q-1)/6) := by
  rw [← he, h]
  have hd : 6*m+1-1 = m*6 := by rw [Nat.add_sub_cancel, Nat.mul_comm]
  rw [hd, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 6),
    Nat.mul_div_cancel _ (by decide : 0 < 6)]

theorem zero_count {p a b n : ℤ} (ha : 0 ≤ a) (he : n = a-b) (hp : p = max (-n) 0)
    (hb : 0 ≤ b) : p ≤ b := by omega

end QV.Density
