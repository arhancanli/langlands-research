import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An endpoint is forced by the integral Swan conductor.
Here n and b are the degree and Swan conductor of the original parameter,
m and u those of the twist. Avoid fractions by clearing denominators. -/

namespace QV.Breaks

variable {n b i j a m u : ℕ}

theorem endpoints_exist (hn : 2 ≤ n) (hb : 2 ≤ b) (hc : n.Coprime b) :
    ∃ i j a c : ℕ, 0 < i ∧ 0 < j ∧ 0 < a ∧ 0 < c ∧ i+j=n ∧ a+c=b ∧
      i*b = n*a+1 ∧ n*c = j*b+1 := by
  obtain ⟨i,hi,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hn
  rw [mul_comm] at h
  have hpos : 0 < i := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  let a := i*b/n
  have ha : i*b = n*a+1 := by
    have e := Nat.mod_add_div (i*b) n
    rw [h] at e
    unfold a
    omega
  have ia : 1 < i*b := lt_of_lt_of_le (by omega : 1 < b) (Nat.le_mul_of_pos_left b hpos)
  have il := Nat.mul_lt_mul_of_pos_right hi (by omega : 0 < b)
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at ha; omega)
  have hab : a < b := Nat.lt_of_mul_lt_mul_left (by omega : n*a < n*b)
  refine ⟨i,n-i,a,b-a,hpos,by omega,hap,by omega,by omega,by omega,ha,?_⟩
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

theorem lower_unique (hc : n.Coprime b) (hi : i < n) (hj : j < n)
    (he : i*b = n*a+1) (hv : j*b ≡ 1 [MOD n]) : j = i := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hj hi
  apply Nat.ModEq.cancel_right_of_coprime hc
  apply hv.trans
  rw [he, Nat.ModEq, Nat.mul_add_mod]

theorem upper_unique (hc : n.Coprime b) (hi : i < n) (hj : j < n)
    (he : n*a = i*b+1) (hv : j*b+1 ≡ 0 [MOD n]) : j = i := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hj hi
  apply Nat.ModEq.cancel_right_of_coprime hc
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  apply hv.trans
  rw [← he, Nat.ModEq]
  simp

theorem lower_endpoint (he : i*b = n*a+1) (hm : m < n)
    (ht : n*u < m*b) (h : m*a ≤ i*u) : m*a = i*u ∧ i ∣ m := by
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le ht.le
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le h
  have hs : m = i*D+n*L := by
    nlinarith only [congrArg (m * ·) he, congrArg (i * ·) hD, congrArg (n * ·) hL]
  have hz : L = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)
    omega
  rw [hz,mul_zero,add_zero] at hs
  exact ⟨by omega, D, hs⟩

theorem upper_endpoint (he : n*a = i*b+1) (hm : m < n)
    (ht : m*b < n*u) (h : i*u ≤ m*a) : m*a = i*u ∧ i ∣ m := by
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le ht.le
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le h
  have hs : m = i*D+n*L := by
    nlinarith only [congrArg (m * ·) he, congrArg (i * ·) hD, congrArg (n * ·) hL]
  have hz : L = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)
    omega
  rw [hz,mul_zero,add_zero] at hs
  exact ⟨by omega, D, hs⟩


theorem lower_depth (hc : n.Coprime b) (hi : i < n) (he : i*b = n*a+1)
    (hm : m < n) (ht : n*u < m*b) (hj : j ≤ m)
    (hv : j*b ≡ 1 [MOD n]) (hval : j*(m*b) ≤ m+j*(n*u)) :
    m*a = i*u ∧ i ∣ m := by
  have hji := lower_unique hc hi (hj.trans_lt hm) he hv
  subst j
  apply lower_endpoint he hm ht
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  nlinarith only [hval, congrArg (m * ·) he]

theorem upper_depth (hc : n.Coprime b) (hi : i < n) (he : n*a = i*b+1)
    (hm : m < n) (ht : m*b < n*u) (hj : j ≤ m)
    (hv : j*b+1 ≡ 0 [MOD n]) (hval : j*(n*u) ≤ m+j*(m*b)) :
    m*a = i*u ∧ i ∣ m := by
  have hji := upper_unique hc hi (hj.trans_lt hm) he hv
  subst j
  apply upper_endpoint he hm ht
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  nlinarith only [hval, congrArg (m * ·) he]

theorem least_rank (hp : 0 < m) (he : i ∣ m) : i ≤ m := Nat.le_of_dvd hp he

theorem complementary (hm : m ≤ n/2) (hp : 0 < m) (hj : i + j = n) (hd : i ∣ m) :
    i ≤ n/2 ∧ n/2 ≤ j := by
  have := least_rank hp hd
  omega

theorem penalty (n b t : ℕ) (hn : 3 ≤ n) (ht : 1 ≤ t) (hb : b+1=n*t) :
    (n-1)*b = n*(b-t)+1 ∧ n*t = 1*b+1 ∧ n/2 < n-1 ∧ 2 ≤ b := by
  have h : t ≤ b := by
    have := Nat.mul_le_mul_right t hn
    omega
  have hb' := Nat.le_mul_of_pos_right n ht
  have hh := Nat.mul_le_mul_left n h
  rw [Nat.sub_mul,Nat.mul_sub,one_mul]
  omega

theorem odd_boundary (r : ℕ) (h : 1 ≤ r) :
    (2*r+1)*1 = r*2+1 ∧ (r+1)*2 = (2*r+1)*1+1 ∧ (2*r+1)/2=r ∧ 3 ≤ 2*r+1 := by
  omega

end QV.Breaks
