import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The regularized one-piece mollifier. The index n is degree minus one. -/
noncomputable section
open intervalIntegral
namespace QV.RayShape

def profile (n : ℕ) (t : ℝ) : ℝ :=
  (((n:ℝ)+1)*t - (1 - (1-t)^(n+1))) / n

def slope (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+1)/n * (1 - (1-t)^n)

theorem derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (profile n) (slope n t) t := by
  have h := ((((hasDerivAt_id' t).const_mul ((n:ℝ)+1)).sub
    ((((hasDerivAt_id' t).const_sub 1).pow (n+1)).const_sub 1)).div_const (n:ℝ))
  convert h using 1
  · rfl
  · simp only [slope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring

theorem endpoints {n : ℕ} (hn : 0 < n) :
    profile n 0 = 0 ∧ slope n 0 = 0 ∧ profile n 1 = 1 := by
  simp [profile,slope,hn.ne']

theorem square_integral {n : ℕ} (hn : 0 < n) :
    (∫ t in (0:ℝ)..1, (slope n t)^2) = (2*(n:ℝ)+2)/(2*n+1) := by
  have h₁ : Continuous (fun t : ℝ => 1 - 2*t^n) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => t^(n+n)) := by fun_prop
  have h₃ : Continuous (fun t : ℝ => 2*t^n) := by fun_prop
  have hi : (∫ t in (0:ℝ)..1, (1-t^n)^2) =
      1-2*(1/((n:ℝ)+1)) + 1/((n:ℝ)+n+1) := by
    have he : (fun t : ℝ => (1-t^n)^2) = (fun t : ℝ => 1 - 2*t^n + t^(n+n)) := by
      funext t
      rw [pow_add]
      ring
    rw [he, integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        integral_sub (continuous_const.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
        integral_const, integral_const_mul, integral_pow, integral_pow]
    simp
  simp only [slope,mul_pow]
  rw [integral_const_mul, integral_comp_sub_left (fun t : ℝ => (1-t^n)^2) 1,
     sub_self,sub_zero,hi]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  ring

theorem excess {n : ℕ} (hn : 0 < n) :
    (∫ t in (0:ℝ)..1, (slope n t)^2) - 1 = 1/(2*(n:ℝ)+1) := by
  rw [square_integral hn]
  field_simp
  ring
end QV.RayShape
