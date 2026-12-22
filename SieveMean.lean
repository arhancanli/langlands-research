import SieveGram
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

noncomputable section
namespace QV.Sieve

/-! Vanishing from a family of nonnegative functions of mean one.
The Gram form can be a subsequential limit of actual finite sums. -/
open Finset

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u : E) (v : I → E) (a : I → ℝ)

theorem moment_transfer
    (pos : ∀ x, 0 ≤ B x x) (symm : ∀ x y, B x y = B y x)
    (hu : B u u = 1) (hv : ∀ i, B (v i) u = 1)
    (cross : ∀ i j, j ≠ i → B (v i) (v j) = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i * (B (v i) (v i) - 1) ≤ 1)
    (unbounded : ∀ t : ℝ, ∃ s : Finset I, t < ∑ i ∈ s, a i)
    (x : E) (m : ℝ) (hx : ∀ i, B x (v i) = m) : B x u = m := by
  have ort : ∀ i j, j ≠ i → B (v i - u) (v j - u) = 0 := by
    intro i j h
    exact center_cross B _ _ _ hu (hv i) ((symm u _).trans (hv j)) (cross i j h)
  have norm : ∀ i, a i * B (v i - u) (v i - u) ≤ 1 := by
    intro i
    rw [center_norm B u (v i) hu (hv i) ((symm u _).trans (hv i))]
    exact hb i
  have eq : ∀ i, B x (v i - u) = m - B x u := by
    intro i
    rw [map_sub, hx i]
  have ht := zero_pairing B (fun i => v i - u) a pos symm ort ha norm unbounded
    x _ eq
  exact (sub_eq_zero.mp ht).symm

theorem exclude_line (x : E) (hc : B (x + u) u = 0)
    (hn : B u u = 1) (h : B x u = 0) : False := by
  rw [map_add, LinearMap.add_apply, h, hn] at hc
  norm_num at hc

theorem complement_norm (x : E) (hu : B u u = 1)
    (hn : B x x = 1) (hv : B x u = 0) (hw : B u x = 0) :
    B (x-u) (x-u) = 2 := by
  simp only [map_sub, LinearMap.sub_apply, hu, hn, hv, hw]
  norm_num

theorem plus_moment (x : E) (hu : B u u = 1)
    (hn : B x x = 1) (hv : B x u = 0) (hw : B u x = 0) :
    B (x+u) (x+u) = 2 := by
  simp only [map_add, LinearMap.add_apply, hu, hn, hv, hw]
  norm_num

theorem unbounded_equal {I : Type*} [Infinite I] (a : I → ℝ)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i, c ≤ a i) :
    ∀ t : ℝ, ∃ s : Finset I, t < ∑ i ∈ s, a i := by
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (t/c)
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq I n
  refine ⟨s, lt_of_lt_of_le ?_ (sum_le_sum (s := s) (f := fun _ => c)
    (g := a) fun i _ => ha i)⟩
  rw [sum_const, nsmul_eq_mul, hs]
  exact (div_lt_iff₀ hc).mp hn

end QV.Sieve
