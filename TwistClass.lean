import TwistMass
import TwistFourier

noncomputable section
namespace QV.Twists

open Finset

variable {ι τ : Type*} (s : Finset ι) (p : ℕ)
variable (u y : τ → ι → ℂ) (w : τ → ℝ)

def total (v : Finset τ) :=
  ∑ j ∈ (range p).erase 0, energy v w (fun x => signal s (u x) (y x) j)

theorem sum_by_place (v : Finset τ) :
    total s p u y w v =
      ∑ x ∈ v, w x * ∑ j ∈ (range p).erase 0, ‖signal s (u x) (y x) j‖^2 := by
  unfold total energy avg
  simp only [mul_sum]
  rw [sum_comm]

theorem separate_classes (v t : Finset τ) (hvt : t ⊆ v)
    (hw : ∀ x ∈ v, 0 ≤ w x) (hp : 0 < p)
    (ht : ∀ x ∈ t, ∀ i ∈ s, (u x i)^p=1)
    (hn : ∀ x ∈ t, ∀ i ∈ s, ‖u x i‖=1)
    (hd : ∀ x ∈ t, Set.InjOn (u x) s) :
    (p - (s.card:ℝ)) * (∑ i ∈ s, energy t w (fun x => y x i)) ≤ total s p u y w v := by
  rw [sum_by_place]
  unfold energy avg
  rw [sum_comm,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hvt
    (fun x hx _ => mul_nonneg (hw x hx) (sum_nonneg fun _ _ => sq_nonneg _)))
  apply sum_le_sum
  intro x hx
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (nonzero_energy s (u x) (y x) p hp (ht x hx) (hn x hx) (hd x hx)) (hw x (hvt hx))

theorem class_bound (v t : Finset τ) (hvt : t ⊆ v)
    (hw : ∀ x ∈ v, 0 ≤ w x) (hp : 0 < p) (hs : 10*s.card ≤ p)
    (ht : ∀ x ∈ t, ∀ i ∈ s, (u x i)^p=1)
    (hn : ∀ x ∈ t, ∀ i ∈ s, ‖u x i‖=1)
    (hd : ∀ x ∈ t, Set.InjOn (u x) s)
    (hf : ∀ i ∈ s, 4/3 ≤ energy t w (fun x => y x i)) :
    (6/5:ℝ)*p*s.card ≤ total s p u y w v := by
  have hsr : 10*(s.card:ℝ) ≤ p := by exact_mod_cast hs
  apply le_trans _ (separate_classes s p u y w v t hvt hw hp ht hn hd)
  have h0 : (s.card:ℝ) * (4/3 : ℝ) ≤ ∑ i ∈ s, energy t w (fun x => y x i) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  apply le_trans _ (mul_le_mul_of_nonneg_left h0
    (show 0 ≤ (p:ℝ)-s.card by linarith [Nat.cast_nonneg (α:=ℝ) s.card]))
  linarith [mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg (α:=ℝ) s.card)]

end QV.Twists
