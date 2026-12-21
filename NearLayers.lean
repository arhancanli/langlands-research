import NearRange

/-! General selection of the coefficient and depth. -/
namespace QV.Nearby
variable {n b p m a g h T j L r s : ℕ}

theorem lower_index (hn : 0 < n) (u : ℕ) :
    ∃ h T, 0 < h ∧ h ≤ n ∧ n*T+h=u+n := by
  have he := Nat.mod_add_div u n
  have hl := Nat.mod_lt u hn
  by_cases h0 : u%n=0
  · exact ⟨n,u/n,hn,le_rfl,by omega⟩
  · exact ⟨u%n,u/n+1,by omega,hl.le,by rw [Nat.mul_add,mul_one]; omega⟩

theorem upper_index (hn : 0 < n) (u : ℕ) :
    ∃ h T, 0 < h ∧ h ≤ n ∧ n*T=u+h := by
  have he := Nat.mod_add_div u n
  have hl := Nat.mod_lt u hn
  exact ⟨n-u%n,u/n+1,by omega,by omega,by rw [Nat.mul_add,mul_one]; omega⟩

theorem remove_multiples {x y l r : ℕ} (he : x+n*l=y+n*r) :
    x ≡ y [MOD n] := by
  unfold Nat.ModEq
  have h := congrArg (· % n) he
  simpa only [Nat.add_mul_mod_self_left] using h

theorem lower_coefficient (he : m*b=n*a+1) (ht : n*T+h=m*g+n) :
    h*b ≡ g [MOD n] := by
  apply remove_multiples (l:=T*b) (r:=a*g+b)
  nlinarith only [congrArg (· * b) ht,congrArg (· * g) he]

theorem upper_coefficient (he : n*a=m*b+1) (ht : n*T=m*g+h) :
    h*b ≡ g [MOD n] := by
  apply remove_multiples (l:=a*g) (r:=T*b)
  nlinarith only [congrArg (· * b) ht,congrArg (· * g) he]

theorem exclude_one (hh : 0 < h) (hj : g+j=b) (he : ¬ n ∣ j)
    (hc : h*b ≡ g [MOD n]) : 2 ≤ h := by
  by_contra! hh'
  have ht : h=1 := by omega
  rw [ht, one_mul, ← hj] at hc
  have := (Nat.modEq_iff_dvd' (Nat.le_add_right g j)).mp hc.symm
  exact he (by simpa using this)

theorem lower_selection (hn : 2 ≤ n) (hm : 0 < m) (hmn : m < n) (hp : n < p)
    (hg : 0 < g) (hj : g+j=b) (hj' : ¬ n ∣ j)
    (hf : m*b=n*a+1) (hu : p*(m*g) ≤ m*b) :
    ∃ h T, 2 ≤ h ∧ h ≤ n ∧ h*b ≡ g [MOD n] ∧
      n*T+h = m*g+n ∧ covers n p (m*b) T := by
  obtain ⟨h,T,hs,hl,ht⟩ := lower_index (show 0 < n by omega) (m*g)
  have hc := lower_coefficient hf ht
  have h2 := exclude_one hs hj hj' hc
  exact ⟨h,T,h2,hl,hc,ht,range_lower hn hm hmn hp hg h2 hl hu ht⟩

theorem upper_selection (hn : 2 ≤ n) (hm : 0 < m) (hmn : m < n) (hp : n < p)
    (hg : 0 < g) (hj : g+j=b) (hj' : ¬ n ∣ j)
    (hf : n*a=m*b+1) (hu : p*(m*g+1) ≤ m*b+1) :
    ∃ h T, 2 ≤ h ∧ h ≤ n ∧ h*b ≡ g [MOD n] ∧
      n*T = m*g+h ∧ covers n p (m*b+1) T := by
  obtain ⟨h,T,hs,hl,ht⟩ := upper_index (show 0 < n by omega) (m*g)
  have hc := upper_coefficient hf ht
  have h2 := exclude_one hs hj hj' hc
  exact ⟨h,T,h2,hl,hc,ht,range_upper hn hm hmn hp hg h2 hl hu ht⟩

theorem perturbation_length (hp : n < p) (hr : r < n) (hj : n*L+r=j) :
    j < p*(n*L+1) := by
  rw [Nat.mul_add,mul_one]
  have := Nat.le_mul_of_pos_left (n*L) (show 0 < p by omega)
  omega

theorem trace_invisible (hg : 0 < g) (hr : r ≤ s) (hj : n*L+r=j) :
    j < n*L+g+s := by omega

end QV.Nearby
