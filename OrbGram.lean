import OrbExhaustion
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace QV.OrbitClass

open Finset
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype J]

def lin (r : J → A → ℤ) (c : J → ℤ) (a : A) : ℤ := ∑ j, c j * r j a

def pair (a b : A → ℤ) : ℤ := ∑ x, a x * b x

theorem pair_left (r : J → A → ℤ) (c : J → ℤ) (f : A → ℤ) :
    pair (lin r c) f = ∑ j, c j * pair (r j) f := by
  simp only [lin,pair,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem pair_swap (f g : A → ℤ) : pair f g = pair g f := by
  simp only [pair,mul_comm]

/-- Equality on a generating list is enough even for signed presentations. -/
theorem gram_transfer (r : J → A → ℤ) (s : J → B → ℤ)
    (hg : ∀ j k, pair (r j) (r k) = pair (s j) (s k))
    (c d : J → ℤ) : pair (lin r c) (lin r d) = pair (lin s c) (lin s d) := by
  rw [pair_left,pair_left]
  apply sum_congr rfl
  intro j _
  rw [pair_swap,pair_left,pair_swap (s j),pair_left]
  simp only [hg]

theorem same_kernel (r : J → A → ℤ) (s : J → B → ℤ)
    (hg : ∀ j k, pair (r j) (r k) = pair (s j) (s k))
    (c : J → ℤ) (h : lin r c = 0) : lin s c = 0 := by
  have e : ∑ b, lin s c b * lin s c b = 0 := by
    change pair (lin s c) (lin s c) = 0
    rw [← gram_transfer r s hg c c,h]
    simp [pair]
  funext b
  simpa using (sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (lin s c b))).mp e b (mem_univ b)

theorem generators_to_fibre [Fintype I] (r : J → A → ℤ) (s : J → B → ℤ)
    (hg : ∀ j k, pair (r j) (r k) = pair (s j) (s k))
    (c : I → J → ℤ) (d : B → ℤ) (m : I → ℤ)
    (hn : ∀ i, pair (lin r (c i)) (lin r (c i)) = 1)
    (ho : ∀ i j, i ≠ j → pair (lin r (c i)) (lin r (c j)) = 0)
    (hd : ∀ b, 0 < d b)
    (hr : ∀ i, 0 < pair (lin s (c i)) d)
    (hp : ∀ b, 0 < ∑ i, m i * lin s (c i) b) :
    ∃ e : I ≃ B, (∀ i, lin s (c i) (e i) = 1) ∧
      (∀ i b, b ≠ e i → lin s (c i) b = 0) ∧
      ∀ i, (∑ j, m j * lin s (c j) (e i)) = m i := by
  apply complete_correspondence (fun i => lin s (c i)) d m hd hr _ _ hp
  · exact fun i => (gram_transfer r s hg _ _).symm.trans (hn i)
  · exact fun i j he => (gram_transfer r s hg _ _).symm.trans (ho i j he)

end QV.OrbitClass
