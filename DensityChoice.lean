import DensityRange

/-! Choose between the ordinary second-factor moments by its length.
The parameter a equals two for the general estimate and one with finite-order ERH. -/
noncomputable section
namespace QV.Density

def cross (a d t : ℝ) := 1/6 + d*t/(9*a)
variable {a d t r n : ℝ}

theorem cross_id (ha : 1 ≤ a) (d t : ℝ) : a * (cross a d t - 1/6) = d*t/9 := by
  have h : a ≠ 0 := by linarith
  unfold cross
  field_simp
  ring

theorem cross_bound (ha : 1 ≤ a) (hd : 0 ≤ d) (ht : 1 ≤ t) :
    cross a d t ≤ 1/6 + d*t/9 := by
  have h : 0 ≤ d*t := mul_nonneg hd (by linarith)
  unfold cross
  exact add_le_add le_rfl (div_le_div_of_nonneg_left h (by norm_num) (by linarith))

theorem small_range (ha : 1 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 2/3) (ht : 1 ≤ t)
    (hr : 1 ≤ r) (hrt : r ≤ t) (he : 5/6*(t-1) = d*cross a d t)
    (hn : n ≤ 1/8) : Choice a d t r n := by
  have hb' : d ≤ 5/6 := by linarith
  rcases le_total n (cross a d t - t/6) with hh|hh
  · refine Or.inr (Or.inl (plain_small hb' hr hrt ?_))
    have hu := cross_bound ha hd ht
    have hx := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-d)
    nlinarith only [hu,hx,he,ht,mul_nonneg hd (show 0 ≤ t by linarith)]
  · refine Or.inr (Or.inr (Or.inr ⟨hn,?_⟩))
    unfold Fits rate invCost
    rw [max_eq_left (sub_nonneg.mpr hr)]
    nlinarith only [he, mul_le_mul_of_nonneg_left hh hd,
      mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hrt)]

theorem mid_room (hd : 0 ≤ d) (hb : d ≤ 2/3) (ht : 1+d/5 ≤ t) :
    3/8 ≤ (1-d)*t := by
  nlinarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1-d),
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ d+14/3 by linarith), hb]

theorem mid_range (ha : 1 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 2/3)
    (ht : 1+d/5 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (he : 5/6*(t-1) = d*cross a d t)
    (hn : 1/8 ≤ n) (hu : n ≤ cross a d t) : Fits d t r n 3 (sixCost a n) := by
  have hroom : 5/6*(t-1) - d*n - d*t/9 + a*max (3*n-1/2) 0/3 ≤ 0 := by
    rcases le_total (3*n-1/2) 0 with h|h
    · rw [max_eq_right h,mul_zero]
      have h1 := cross_bound ha hd (by linarith : 1 ≤ t)
      have h2 := mid_room hd hb ht
      nlinarith only [he, mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hd,
        mul_le_mul_of_nonneg_left hn hd]
    · rw [max_eq_left h]
      nlinarith only [he, cross_id ha d t,
        mul_nonneg (show 0 ≤ a-d by linarith) (sub_nonneg.mpr hu)]
  unfold Fits rate invCost sixCost
  rw [max_eq_left (sub_nonneg.mpr hr)]
  nlinarith only [hroom, mul_nonneg (show 0 ≤ 5/6-d by linarith) (sub_nonneg.mpr hrt)]

theorem short_range (ha : 1 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 2/3)
    (hrt : r ≤ shortLen a d) (hl : shortLen a d ≤ r+n) :
    Choice a d (shortLen a d) r n := by
  obtain ⟨ht,he⟩ := short_identity ha hd hb
  rcases le_total r 1 with hr|hr
  · exact Or.inl (fourth_first hd hl hr)
  rcases le_total n (1/8) with hn|hn
  · exact small_range ha hd hb (by linarith) hr hrt he hn
  rcases le_total n (cross a d (shortLen a d)) with hu|hu
  · exact Or.inr (Or.inr (Or.inl (mid_range ha hd hb ht hr hrt he hn hu)))
  · exact Or.inl (fourth_last (by linarith) hr hrt
        (he.le.trans (mul_le_mul_of_nonneg_left hu hd)))

end QV.Density
