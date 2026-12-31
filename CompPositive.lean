import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.Companions

open Finset

variable {I O : Type} [Fintype I] [Fintype O]

/-- A positive total multiplicity above an orbit forces a positive
coefficient on at least one of the terms incident with it. -/
theorem representative (a : I → ℤ) (m : I → ℕ)
    (hm : 0 < ∑ i, a i * (m i : ℤ)) :
    ∃ i : {j // 0 < a j}, 0 < m i.val := by
  by_contra h
  apply (not_le.mpr hm)
  refine sum_nonpos fun i _ => ?_
  by_cases ha : 0 < a i
  · have hx : m i = 0 := Nat.eq_zero_of_not_pos fun h' => h ⟨⟨i,ha⟩,h'⟩
    simp [hx]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (Int.natCast_nonneg _)

theorem count_orbits_le (a : I → ℤ) (m : I → O → ℕ)
    (hone : ∀ i x y, 0 < m i x → 0 < m i y → x = y)
    (htop : ∀ x, 0 < ∑ i, a i * (m i x : ℤ)) :
    Fintype.card O ≤ Fintype.card {j // 0 < a j} := by
  choose f hf using fun x : O => representative a (fun i => m i x) (htop x)
  apply Fintype.card_le_of_injective f
  intro x y he
  apply hone (f y).val x y _ (hf y)
  rw [← he]
  exact hf x

theorem positive_indicator (z : ℤ) : (if 0 < z then 1 else 0 : ℤ) ≤ z*z := by
  split
  · exact Int.mul_pos ‹0 < z› ‹0 < z›
  · exact mul_self_nonneg _

theorem unit_coefficient (z : ℤ) (h : (if 0 < z then 1 else 0 : ℤ) = z*z) :
    z = 0 ∨ z = 1 := by
  split at h
  · right
    have hx : z * 1 ≤ z * z := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_one, ← h] at hx
    omega
  · left
    exact (mul_eq_zero.mp h.symm).elim id id

/-- Signed integral descent. Each ambient simple can meet at most one
orbit. Equality of the squared norm and the orbit count makes every
coefficient zero or one, including terms invisible in restriction. -/
theorem signed_descent (a : I → ℤ) (m : I → O → ℕ)
    (hone : ∀ i x y, 0 < m i x → 0 < m i y → x = y)
    (htop : ∀ x, 0 < ∑ i, a i * (m i x : ℤ))
    (hn : ∑ i, a i * a i = (Fintype.card O : ℤ)) :
    ∀ i, a i = 0 ∨ a i = 1 := by
  let b : I → ℤ := fun i => if 0 < a i then 1 else 0
  have lower : ∀ i ∈ univ, b i ≤ a i * a i := fun i _ => positive_indicator (a i)
  have he : ∑ i, b i = ∑ i, a i * a i := by
    apply le_antisymm (sum_le_sum lower)
    unfold b
    rw [hn, sum_boole, ← Fintype.card_subtype]
    exact Int.ofNat_le.mpr (count_orbits_le a m hone htop)
  intro i
  exact unit_coefficient (a i) ((sum_eq_sum_iff_of_le lower).mp he i (mem_univ i))

end QV.Companions
