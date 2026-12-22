import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Commute.Defs

noncomputable section
namespace QV.Tower3

/-! From a projectively central involution to actual centrality,
and separation of the eigenvalues of binary symmetric powers. -/

variable {G : Type*} [Group G]

theorem double_and_triple (x : G) (hs : x^2 = 1) (ht : x^3 = 1) : x = 1 := by
  rw [pow_succ x 2,hs,one_mul] at ht
  exact ht

theorem involution_scalar (u v z : G) (hu : u^2 = 1) (hv : v^2 = 1)
    (e : v = z*u) (hc : Commute z u) (hz : z^3 = 1) : v = u := by
  rw [e,hc.mul_pow,hu,mul_one] at hv
  rw [e, double_and_triple z hv hz, one_mul]

theorem conjugation_trivial (c g z : G) (h : g*c*g⁻¹ = z*c)
    (hc : c^2 = 1) (comm : Commute z c) (det : z^3 = 1) :
    Commute g c := by
  have he : (g*c*g⁻¹)^2 = 1 := by rw [conj_pow,hc,mul_one,mul_inv_cancel]
  exact mul_inv_eq_iff_eq_mul.mp (involution_scalar c _ z hc he h comm det)

theorem power_separation (x : G) (a : ℕ)
    (hx : ∀ n, 0 < n → n ≤ a → x^(2*n) ≠ 1) (i j : ℕ)
    (hi : i ≤ a) (hj : j ≤ a) (he : x^(2*i) = x^(2*j)) : i = j := by
  have step : ∀ k l : ℕ, k < l → l ≤ a → x^(2*k) = x^(2*l) → False := by
    intro k l hk hl heq
    apply hx (l-k) (by omega) (by omega)
    apply mul_left_cancel (a := x^(2*k))
    rw [← pow_add, show 2*k+2*(l-k) = 2*l by omega, mul_one, heq]
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (step i j h hj he).elim
  · exact h
  · exact (step j i h hi he.symm).elim

theorem symmetric_weights (x : G) (a i : ℕ) (hi : i ≤ a) :
    x^(a-i)*(x⁻¹)^i * x^(2*i) = x^a := by
  rw [inv_pow, mul_assoc, Nat.two_mul, pow_add, inv_mul_cancel_left,
    ← pow_add, Nat.sub_add_cancel hi]

end QV.Tower3
