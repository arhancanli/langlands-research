import CubicFourier
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.Cubic

open Finset

variable {G : Type*} [Fintype G]

theorem strict_sum (f : G → ℂ) (g : G) (hg : (f g).re ≤ 0)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ x, f x).re < Fintype.card G := by
  rw [Complex.re_sum]
  calc
    _ < ∑ _ : G, (1 : ℝ) := by
      apply sum_lt_sum
      · intro i _
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hf i))
      · exact ⟨g, mem_univ _, lt_of_le_of_lt hg zero_lt_one⟩
    _ = _ := by simp

theorem no_pole (f : G → ℂ) (g : G) (hg : (f g).re ≤ 0)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (d : ℤ) (hl : ∑ x, f x = (Fintype.card G : ℂ) * d) : d ≤ 0 := by
  have hs := strict_sum f g hg hf
  rw [hl] at hs
  simp at hs
  by_contra! hc
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
  have hn : (0 : ℝ) ≤ Fintype.card G := by positivity
  nlinarith

theorem descent_order (X : G → Type*) [∀ g, Fintype (X g)] [∀ g, DecidableEq (X g)]
    (σ : ∀ g, X g → X g) (a : ∀ g, X g → ℤ) (χ : ∀ g, X g → ℂ)
    (hs : ∀ g, Orders (σ g) (a g))
    (hu : ∀ g i, ‖χ g i‖=1) (one : G) (h1 : ∀ i, χ one i=1)
    (d : ℤ) (hl : (∑ g, ∑ i, χ g i * (a g i : ℂ)) = (Fintype.card G : ℂ)*d) :
    d ≤ 0 := by
  apply no_pole (fun g => ∑ i, χ g i * (a g i : ℂ)) one _ _ d hl
  · simp only [h1]
    exact fourier_identity (hs one)
  · exact fun g => fourier_bound (hs g) _ (hu g)

end QV.Cubic
