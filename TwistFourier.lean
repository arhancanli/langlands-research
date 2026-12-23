import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace QV.Twists

open Finset
open scoped ComplexConjugate

variable {ι : Type*} (s : Finset ι) (u y : ι → ℂ) (p : ℕ)

def signal (j : ℕ) := ∑ i ∈ s, u i ^ j * y i

theorem root_sum (a b : ℂ) (ha : a^p=1) (hb : b^p=1) (hn : ‖b‖=1) (hne : a≠b) :
    (∑ j ∈ range p, (a * conj b)^j)=0 := by
  have hmul : b*conj b=1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  have h : a*conj b ≠ 1 := fun he => hne (mul_right_cancel₀
    (right_ne_zero_of_mul_eq_one hmul) (he.trans hmul.symm))
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
  rw [geom_sum_mul,mul_pow,ha,← map_pow,hb,map_one,one_mul,sub_self]

theorem root_cross (a b x z : ℂ) (ha : a^p=1) (hb : b^p=1) (hn : ‖b‖=1) (hne : a≠b) :
    (∑ j ∈ range p, (a^j*x)*conj (b^j*z))=0 := by
  rw [← zero_mul (x*conj z),← root_sum p a b ha hb hn hne, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_pow, mul_pow]
  ring

theorem signal_energy (ht : ∀ i ∈ s, u i ^ p=1) (hu : ∀ i ∈ s, ‖u i‖=1)
    (hd : Set.InjOn u s) :
    (∑ j ∈ range p, ‖signal s u y j‖^2) = p * ∑ i ∈ s, ‖y i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, signal, map_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · have he : u i * conj (u i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hu i hi,one_pow,Complex.ofReal_one]
    trans ∑ _j ∈ range p, y i * conj (y i)
    · refine sum_congr rfl fun j _ => ?_
      rw [map_mul,map_pow,mul_mul_mul_comm,← mul_pow,he, one_pow, one_mul]
    rw [sum_const,card_range,nsmul_eq_mul]
  · exact fun k hk hk' => root_cross p _ _ _ _ (ht i hi) (ht k hk) (hu k hk)
      (fun e => hk' (hd hk hi e.symm))

theorem nonzero_energy (hp : 0 < p)
    (ht : ∀ i ∈ s, u i ^ p=1) (hu : ∀ i ∈ s, ‖u i‖=1) (hd : Set.InjOn u s) :
    (p - (s.card:ℝ))*(∑ i ∈ s, ‖y i‖^2) ≤
      ∑ j ∈ (range p).erase 0, ‖signal s u y j‖^2 := by
  have h : ‖∑ i ∈ s, y i‖^2 ≤ s.card * ∑ i ∈ s, ‖y i‖^2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖y i‖)
  have ht' := sum_erase_add (range p) (fun j => ‖signal s u y j‖^2) (mem_range.mpr hp)
  rw [signal_energy s u y p ht hu hd, show signal s u y 0 = ∑ i ∈ s, y i by simp [signal]] at ht'
  linarith

end QV.Twists
