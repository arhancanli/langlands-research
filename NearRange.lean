import BreakFarey

/-!
The two variation regimes in nearby.tex.  Scaled variable B denotes mnD,
u denotes mg, T is m times the valuation exposed by interpolation.
-/
namespace QV.Nearby

variable {n b p m a g h T B u : ℕ}

def covers (n p B T : ℕ) : Prop :=
  2*n*T < B ∧ T ≤ B / (p*n) + 1

theorem floor_bound (hp : 0 < p) (hn : 0 < n) (hu : p*u ≤ B)
    (ht : n*T ≤ u+n) : T ≤ B/(p*n)+1 := by
  cases T with
  | zero => exact Nat.zero_le _
  | succ T =>
    rw [Nat.mul_succ] at ht
    have ht' : n*T ≤ u := by omega
    have hc := (Nat.mul_le_mul_left p ht').trans hu
    rw [← mul_assoc,mul_comm (p*n)] at hc
    exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le (Nat.mul_pos hp hn)).mpr hc)

theorem lower_small (hn : 2 ≤ n) (hm : 0 < m) (hp : n < p)
    (hg : 0 < g) (hh : 2 ≤ h) (he : g = 1 → h=m)
    (hu : p*(m*g) ≤ B) (ht : n*T+h = m*g+n) : 2*n*T < B := by
  have hnt : 2*n*T = 2*(n*T) := mul_assoc 2 n T
  by_cases hg1 : g=1
  · have e := he hg1
    rw [hg1, mul_one] at ht hu
    have hh' := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
    omega
  · have : 2 ≤ m*g := (by omega : 2 ≤ g).trans (Nat.le_mul_of_pos_left g hm)
    have mul := Nat.mul_le_mul_left (p-2) this
    have h' : (p-2)*(m*g)+2*(m*g)=p*(m*g) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : 2 ≤ p)]
    omega

theorem upper_small (hn : 2 ≤ n) (hm : 0 < m) (hp : n < p)
    (hg : 0 < g) (hh : h ≤ n) (he : g = 1 → h+m=n)
    (hu : p*(m*g+1) ≤ B) (ht : n*T = m*g+h) : 2*n*T < B := by
  rw [mul_assoc,ht]
  by_cases hg1 : g=1
  · have e := he hg1
    rw [hg1, mul_one] at hu ⊢
    have hh' := Nat.mul_le_mul_left p (show 2 ≤ m+1 by omega)
    omega
  · have : 2 ≤ m*g := (by omega : 2 ≤ g).trans (Nat.le_mul_of_pos_left g hm)
    have mul := Nat.mul_le_mul_left (p-2) this
    have h' : (p-2)*(m*g)+2*(m*g)=p*(m*g) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : 2 ≤ p)]
    rw [Nat.mul_add, mul_one] at hu
    omega

theorem lower_h_one (hm : m < n) (hh : 0 < h) (hh' : h ≤ n)
    (ht : n*T+h = m*g+n) (hg : g=1) : h=m ∨ (m=0 ∧ h=n) := by
  rw [hg,mul_one] at ht
  by_cases hT : T=0
  · rw [hT,mul_zero] at ht; omega
  by_cases hT' : T=1
  · rw [hT',mul_one] at ht; omega
  have := Nat.mul_le_mul_left n (show 2 ≤ T by omega)
  omega

theorem upper_h_one (hm : m < n) (hh : 0 < h) (hh' : h ≤ n)
    (ht : n*T = m*g+h) (hg : g=1) : h+m=n := by
  rw [hg,mul_one] at ht
  have ht0 : T ≠ 0 := by intro he; rw [he,mul_zero] at ht; omega
  by_cases he : T=1
  · rw [he,mul_one] at ht; omega
  have := Nat.mul_le_mul_left n (show 2 ≤ T by omega)
  omega

theorem range_lower (hn : 2 ≤ n) (hm : 0 < m) (hmn : m < n) (hp : n < p)
    (hg : 0 < g) (hh : 2 ≤ h) (hh' : h ≤ n)
    (hu : p*(m*g) ≤ B) (ht : n*T+h = m*g+n) : covers n p B T :=
  ⟨lower_small hn hm hp hg hh
    (fun hg1 => (lower_h_one hmn (by omega) hh' ht hg1).resolve_right (by omega)) hu ht,
    floor_bound (by omega) (by omega) hu (by omega)⟩

theorem range_upper (hn : 2 ≤ n) (hm : 0 < m) (hmn : m < n) (hp : n < p)
    (hg : 0 < g) (hh : 2 ≤ h) (hh' : h ≤ n)
    (hu : p*(m*g+1) ≤ B) (ht : n*T = m*g+h) : covers n p B T :=
  ⟨upper_small hn hm hp hg hh' (upper_h_one hmn (by omega) hh' ht) hu ht,
    floor_bound (by omega) (by omega) hu (by omega)⟩

end QV.Nearby
