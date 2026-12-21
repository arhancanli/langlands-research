import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Power sums with no assumption on the separation of the roots. -/
noncomputable section

namespace QV.Arthur
open Finset

variable {ι : Type*} {E : Finset ι} {z c : ι → ℂ} {A b δ : ℝ} {N n : ℕ}

def wave (E : Finset ι) (z c : ι → ℂ) (n : ℕ) := ∑ i ∈ E, c i * z i ^ n

theorem slide (α : ℂ) :
    wave E z (fun i => (z i - α) * c i) n =
      wave E z c (n+1) - α * wave E z c n := by
  unfold wave
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem drop [DecidableEq ι] {i : ι} (hi : i ∉ E) :
    wave E z (fun j => (z j - z i) * c j) n =
      wave (insert i E) z c (n+1) - z i * wave (insert i E) z c n := by
  rw [← slide]
  simp [wave, sum_insert hi]

theorem doubleBound {x y α : ℂ} (ha : ‖α‖=1) (hx : ‖x‖≤δ) (hy : ‖y‖≤δ) :
    ‖x - α*y‖ ≤ 2 * δ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, ha, one_mul, two_mul]
  exact add_le_add hx hy

theorem retreat {x y α : ℂ} (ha : ‖α‖=1) :
    ‖x‖ ≤ ‖y‖ + ‖y - α*x‖ := by
  have h := norm_sub_le y (y-α*x)
  simpa [sub_sub_cancel, norm_mul, ha] using h

theorem backwards (hA : 1 ≤ A) (hb : 1 ≤ b) (hscale : A + 2 * b ≤ A * b)
    (hδ : 0 ≤ δ) (hz : ∀ i ∈ E, ‖z i‖ = 1)
    (h : ∀ k, N ≤ k → k < N + E.card → ‖wave E z c k‖ ≤ δ)
    (hn : n ≤ N) : ‖wave E z c n‖ ≤ δ * A^E.card * b^(N-n) := by
  classical
  induction E using Finset.induction_on generalizing n c δ with
  | empty =>
    simp only [wave, sum_empty, norm_zero, card_empty, pow_zero, mul_one]
    exact mul_nonneg hδ (pow_nonneg (by linarith) _)
  | @insert i E hi ih =>
    have hz0 := hz i (mem_insert_self _ _)
    have hsmall (k : ℕ) (hk : N ≤ k) (hkn : k < N + E.card) :
        ‖wave E z (fun j => (z j-z i)*c j) k‖ ≤ 2*δ := by
      rw [drop hi]
      rw [card_insert_of_notMem hi] at h
      exact doubleBound hz0 (h (k+1) (by omega) (by omega)) (h k hk (by omega))
    have hE (k : ℕ) (hk : k ≤ N) := ih (by positivity : 0 ≤ 2*δ)
      (fun j hj => hz j (mem_insert_of_mem hj)) hsmall hk
    have hA0 : 0 ≤ A := by linarith
    have hb0 : 0 ≤ b := by linarith
    induction hn using Nat.decreasingInduction with
    | self =>
      have h0 := h N le_rfl (by rw [card_insert_of_notMem hi]; omega)
      rw [Nat.sub_self, pow_zero, mul_one]
      exact h0.trans (le_mul_of_one_le_right hδ (one_le_pow₀ hA))
    | of_succ k hk hyp =>
      refine (retreat (x := wave (insert i E) z c k)
        (y := wave (insert i E) z c (k+1)) hz0).trans ?_
      rw [← drop hi]
      refine (add_le_add hyp (hE k (by omega))).trans ?_
      rw [card_insert_of_notMem hi, show N-k = N-(k+1)+1 by omega, pow_succ b, pow_succ A]
      have hs := mul_le_mul_of_nonneg_left hscale
        (show 0 ≤ δ*A^E.card*b^(N-(k+1)) by positivity)
      linarith only [hs]

end QV.Arthur
