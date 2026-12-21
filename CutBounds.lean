import NearLayers

/-! Cardinality, denominator and depth bounds with the residue degree
and ramification factors separated. -/
namespace QV.Cut
open QV.Nearby

variable {n k N j M p r g m T b h u L v : ℕ}

theorem lower_length (hn : n=k*N) (hk : 0 < k) (hN : 2 ≤ N) (hp : n < p)
    (hv : v ≤ N) (h1 : k=1 → v<N) : v+1<p := by
  by_cases he : k=1
  · have hh := h1 he; rw [he,one_mul] at hn; omega
  have := Nat.mul_le_mul_right N (by omega : 2 ≤ k)
  omega

theorem no_last_remainder (hb : b+1=N*u) (hg : g+j=b)
    (hj : j=N*L+v) (hv : v<N) (he : ¬ N ∣ g) : v+2 ≤ N := by
  by_contra! h
  have ht : g+N*(L+1)=N*u := by rw [Nat.mul_add,mul_one]; omega
  apply he
  exact ⟨u-(L+1),by rw [Nat.mul_sub]; omega⟩

theorem many_nodes (hn : n=k*N) (hp : n < p) (hm : M ≤ k)
    (hv : v+2≤N) : M*(v+1)<p-M := by
  have ha := Nat.mul_le_mul hm hv
  rw [Nat.mul_add,mul_two] at ha
  rw [Nat.mul_add,mul_one]
  omega

theorem many_trace_nodes (hn : n=k*N) (hp : n < p) (hm : M ≤ k)
    (hv : v<N) (d : ℕ) : p^d*(v*M)<p^(d+1)-M := by
  have h : (v+1)*M < p := (Nat.mul_le_mul (Nat.succ_le_of_lt hv) hm).trans_lt
    (by rw [mul_comm,← hn]; exact hp)
  have hd : 0 < p^d := Nat.pow_pos (by omega : 0 < p)
  have ht := Nat.mul_lt_mul_of_pos_left h hd
  rw [Nat.add_mul,one_mul,Nat.mul_add] at ht
  have := Nat.le_mul_of_pos_left M hd
  rw [pow_succ]
  omega

theorem high_bound (hN : 2 ≤ N) (hg : 0 < g) (hm : 0 < m)
    (ht : N*T ≤ m*g+N) : T ≤ m*g := by
  have := Nat.mul_pos hm hg
  by_contra! h
  have h1 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1
  have := Nat.mul_le_mul_right (m*g) hN
  omega

theorem high_composite (hn : n=k*N) (hk : 2 ≤ k) (hp : n<p)
    (hN : 2 ≤ N) (hg : 0 < g) (hm : 0 < m)
    (ht : N*T ≤ m*g+N) (hb : p*g ≤ b) : 2*N*T < m*b := by
  have hn' := Nat.mul_le_mul_right N hk
  have hp' : 2*N < p := by omega
  have ht' := high_bound hN hg hm ht
  calc
    _ ≤ 2*N*(m*g) := Nat.mul_le_mul_left _ ht'
    _ < p*(m*g) := Nat.mul_lt_mul_of_pos_right hp' (Nat.mul_pos hm hg)
    _ = m*(p*g) := by ring
    _ ≤ m*b := Nat.mul_le_mul_left m hb

theorem high_collision (hn : n=k*N) (hk : 2 ≤ k) (hp : n<p) (hN : 2 ≤ N)
    (hg : 0 < g) (hb : p*g ≤ b) : 2*(b+1) < p*b := by
  have ha := Nat.mul_le_mul_right N hk
  have h1 : 5 ≤ p := by omega
  have h2 := Nat.le_mul_of_pos_right p hg
  have := Nat.mul_le_mul_right b h1
  omega

theorem upper_loss (r u g N : ℕ) (hg : 0 < g) (hr : 2 ≤ r)
    (he : u+(r-1)*(g+1) ≤ N) : r+u ≤ N := by
  have := Nat.mul_le_mul_left (r-1) (show 2 ≤ g+1 by omega)
  omega

end QV.Cut
