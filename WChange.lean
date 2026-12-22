import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Wild

variable {R : Type*} [CommRing R]

def move (a : R) (N : ℕ) (x : R) : R := x^(N+1) - a^N * x

def coarse (a : R) (m j : ℕ) (z : R) : R := z * (z^j - a^(m*j))^m

theorem move_product (a x : R) (N : ℕ) :
    move a N x = x*(x^N-a^N) := by
  rw [move, pow_succ]
  ring

theorem change_scale (a x : R) (N : ℕ) :
    move a N (a*x) = a^(N+1) * (x^(N+1)-x) := by
  rw [move, mul_pow, pow_succ a]
  ring

theorem deck (a x ζ : R) (m j : ℕ) (hζ : ζ^m = 1) :
    move a (m*j) (ζ*x) = ζ*move a (m*j) x := by
  rw [move_product, move_product,mul_pow,pow_mul ζ,hζ,one_pow,one_mul,mul_assoc]

theorem descends (a x : R) (m j : ℕ) :
    move a (m*j) x ^ m = coarse a m j (x^m) := by
  rw [move_product,mul_pow,coarse,← pow_mul]

theorem tilts {S : Type*} [CommRing S] (r : R →+* S) {a : R} (ha : r a = 0)
    (x : R) {N : ℕ} (hN : 0 < N) :
    r (move a N x) = (r x)^(N+1) := by
  simp [move,ha,zero_pow hN.ne']

theorem reduction {S : Type*} [CommRing S] (r : R →+* S) {a : R} (ha : r a = 0)
    (z : R) {m j : ℕ} (h : 0 < m*j) :
    r (coarse a m j z) = (r z)^(m*j+1) := by
  rw [coarse,map_mul,map_pow,map_sub,map_pow,map_pow,ha,zero_pow h.ne',sub_zero,
    ← pow_mul, Nat.mul_comm j, pow_succ, mul_comm]

theorem solve_scaled {K : Type*} [Field K] {a x b : K} (N : ℕ) (ha : a ≠ 0)
    (hb : move a N x = b) : (x/a)^(N+1) - x/a = b / a^(N+1) := by
  apply (eq_div_iff (pow_ne_zero _ ha)).2
  rw [mul_comm,← change_scale, mul_div_cancel₀ _ ha, hb]

theorem reduction_of_solution {S : Type*} [CommRing S]
    (r : R →+* S) {x c : R} {d : ℕ} (h : x^d-x=c) : (r x)^d-r x = r c := by
  rw [← map_pow,← map_sub,h]

end QV.Wild
