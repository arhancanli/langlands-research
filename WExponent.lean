import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Wild

theorem universal_power {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (h : q.Coprime m)
    (B : ℕ) : ∃ n : ℕ, 0 < n ∧ m ∣ q^n-1 ∧ 1 < q^n ∧ ∀ r, 0 < r → r ≤ B → r ∣ n := by
  let n := Nat.totient m * B.factorial
  have hn : 0 < n := Nat.mul_pos (Nat.totient_pos.mpr hm) (Nat.factorial_pos B)
  have he : q^n ≡ 1 [MOD m] := by
    rw [show n = Nat.totient m * B.factorial from rfl, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient h).pow B.factorial
  refine ⟨n,hn,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he),
    one_lt_pow₀ hq hn.ne', ?_⟩
  intro r hr hr'
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hr hr') _

theorem coefficient_period {q n r : ℕ} (h : r ∣ n) :
    ∃ t : ℕ, q^n = (q^r)^t := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,pow_mul _ _ _⟩

theorem order_over_constants {G C : Type*} [Group G] [Group C]
    (π : G →* C) (s : G) (n : ℕ) (hn : s^n = 1) (hc : orderOf (π s) = n) :
    orderOf s = n := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hn)
  rw [← hc]
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem constants_intersection {G C : Type*} [Group G] [Group C]
    (π : G →* C) (s : G) (n : ℕ) (hn : s^n = 1) (hc : orderOf (π s) = n)
    {j : ℕ} (h : π (s^j) = 1) : s^j = 1 := by
  rw [map_pow] at h
  rw [← orderOf_dvd_iff_pow_eq_one, order_over_constants π s n hn hc,← hc]
  exact orderOf_dvd_of_pow_eq_one h

end QV.Wild
