import WChange
import Mathlib.Analysis.Normed.Field.Ultra

noncomputable section
namespace QV.Wild

open IsUltrametricDist
variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem ultradiff (x y : L) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max x (-y)

theorem large_sub {x y : L} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  apply le_antisymm
  · simpa [max_eq_left h.le] using ultradiff x y
  have hu := norm_add_le_max (x-y) y
  rw [sub_add_cancel] at hu
  exact (le_max_iff.mp hu).resolve_right (not_le.mpr h)

theorem radius_upper {x a : L} {N : ℕ} (hx : ‖x‖ ≤ ‖a‖) :
    ‖move a N x‖ ≤ ‖a‖^(N+1) := by
  rw [move_product,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (ultradiff _ _) (norm_nonneg x))
  rw [norm_pow,norm_pow,max_eq_right (pow_le_pow_left₀ (norm_nonneg x) hx N),pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem radius_strict {x a : L} {N : ℕ} (hx : ‖x‖ < ‖a‖) :
    ‖move a N x‖ < ‖a‖^(N+1) := by
  rw [move_product,norm_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ultradiff _ _) (norm_nonneg x))
  rw [norm_pow,norm_pow,max_eq_right (pow_le_pow_left₀ (norm_nonneg x) hx.le N),pow_succ,mul_comm]
  exact mul_lt_mul_of_pos_left hx (pow_pos (lt_of_le_of_lt (norm_nonneg _) hx) N)

theorem radius_out {x a : L} {N : ℕ} (h : 0 < N) (hx : ‖a‖ < ‖x‖) :
    ‖move a N x‖ = ‖x‖^(N+1) := by
  have hh : ‖a^N‖ < ‖x^N‖ := by
    rw [norm_pow,norm_pow]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) h.ne'
  rw [move_product,norm_mul,large_sub hh,norm_pow,pow_succ,mul_comm]

theorem radius_fibre {x a : L} {N : ℕ} (h : 0 < N) :
    ‖move a N x‖ = ‖a‖^(N+1) → ‖x‖ = ‖a‖ := by
  intro hx
  rcases lt_trichotomy ‖x‖ ‖a‖ with hlt|he|hgt
  · exact False.elim ((radius_strict hlt).ne hx)
  · exact he
  · rw [radius_out h hgt] at hx
    exact False.elim (ne_of_lt (pow_lt_pow_left₀ hgt (norm_nonneg _) (Nat.succ_ne_zero N)) hx.symm)

theorem larger_fibre {x a : L} {N : ℕ} (h : 0 < N)
    (hx : ‖a‖^(N+1) < ‖move a N x‖) :
    ‖a‖ < ‖x‖ ∧ ‖move a N x‖ = ‖x‖^(N+1) := by
  have hax := lt_of_not_ge (fun he => (not_le.mpr hx) (radius_upper he))
  exact ⟨hax,radius_out h hax⟩

theorem unit_fibre {x a : L} {N : ℕ} (h : 0 < N) (ha : a ≠ 0)
    (hx : ‖move a N x‖ = ‖a‖^(N+1)) :
    ‖x/a‖ = 1 ∧ ‖move a N x / a^(N+1)‖ = 1 := by
  have hp := norm_ne_zero_iff.mpr ha
  rw [norm_div,norm_div,norm_pow,radius_fibre h hx,hx,div_self hp,div_self (pow_ne_zero _ hp)]
  exact ⟨rfl,rfl⟩

end QV.Wild
