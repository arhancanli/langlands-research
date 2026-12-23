import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace QV.Twists

open scoped ComplexConjugate

def dist (z : ℂ) : ℝ := ‖1-z‖^2

def projection (u a : ℂ) := u + a * conj u

def packet (z r t : ℂ) := z*r + (1-z)*t

theorem squared_add (r t : ℂ) :
    ‖r+t‖^2 = ‖r‖^2 + ‖t‖^2 + 2*(r*conj t).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem dist_lower (z : ℂ) (hz : ‖z‖=1) (h : z.re ≤ -(1/2)) :
    3 ≤ dist z := by
  have h1 : z.re*z.re+z.im*z.im=1 := by
    simpa only [Complex.normSq_apply,hz,one_pow] using Complex.normSq_eq_norm_sq z
  simp only [dist, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

theorem proj_mass (u a : ℂ) (ha : ‖a‖=1) :
    ‖projection u a‖^2 = 2*‖u‖^2 + 2*(conj a*u^2).re := by
  rw [projection, squared_add, norm_mul, ha, one_mul, RCLike.norm_conj,
      map_mul, starRingEnd_self_apply, sq u]
  ring_nf

theorem proj_dot (u a t : ℂ) (ht : a*conj t=t) :
    (projection u a*conj t).re = 2*(u*conj t).re := by
  rw [projection, add_mul, mul_comm a, mul_assoc, ht, Complex.add_re]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem packet_mass (z r t : ℂ) (hz : ‖z‖=1) :
    ‖packet z r t‖^2 = ‖r‖^2 + dist z*‖t‖^2 - 2*((1-z)*r*conj t).re := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have he : z*r*conj ((1-z)*t) = -((1-z)*r*conj t) := by
    rw [map_mul, map_sub, map_one]
    linear_combination -(r*conj t)*hh
  rw [packet, squared_add, he, Complex.neg_re, norm_mul, hz, one_mul,
      norm_mul, mul_pow, dist]
  ring

theorem packet_bound (z r t a : ℂ) (hz : ‖z‖=1) (ha : ‖a‖=1) (ht : a*conj t=t) :
    (1-dist z/2)*‖r‖^2 + (dist z-1)*‖t‖^2 -
      (conj a * ((1-z)*r)^2).re/2 ≤ ‖packet z r t‖^2 := by
  let u := (1-z)*r
  have he := squared_add (projection u a) (-(2:ℂ)*t)
  rw [proj_mass u a ha, norm_mul (-(2:ℂ)), norm_neg, Complex.norm_ofNat,
    map_mul, map_neg, map_ofNat, mul_left_comm (projection u a) (-(2:ℂ)),
    neg_mul (2:ℂ) (projection u a * conj t), Complex.neg_re, two_mul (projection u a * conj t), Complex.add_re] at he
  have hn : ‖u‖^2=dist z*‖r‖^2 := by unfold u dist; rw [norm_mul, mul_pow]
  rw [proj_dot u a t ht, hn] at he
  rw [packet_mass _ _ _ hz]
  have h0 := sq_nonneg ‖projection u a + -(2:ℂ)*t‖
  rw [he] at h0
  dsimp [u] at h0
  linarith

end QV.Twists
