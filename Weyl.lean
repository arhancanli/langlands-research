import LowerMellin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-! Rational Bruhat and local Whittaker calculations with the convention
    w = [[0,1],[-1,0]]. All matrix identities hold over arbitrary fields. -/
noncomputable section
open Matrix MeasureTheory Set
namespace QV.Angular.Weyl

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
variable {K : Type*} [Field K]
def upper (x : K) : M K := !![1,x;0,1]
def lower (x : K) : M K := !![1,0;x,1]
def diag (x : K) : M K := !![x,0;0,1]
def scalar (x : K) : M K := !![x,0;0,x]
def w : M K := !![0,1;-1,0]

theorem bruhat {c : K} (hc : c ≠ 0) :
    lower c = !![-1/c,-1;0,-c] * w * upper (1/c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, w, mul_apply, Fin.sum_univ_two, hc]
  field_simp
  ring

theorem opposite_inverse (c : K) : lower c * lower (-c) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, mul_apply, Fin.sum_univ_two, one_apply]

theorem vertical {c r : K} (hc : c ≠ 0) (hr : r ≠ 0) :
    lower c * (upper (-1/c) * diag r) =
      scalar (-c*r) * upper (1/c) * diag (1/(c^2*r)) * w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, upper, scalar, diag, w, mul_apply, Fin.sum_univ_two] <;>
      field_simp
  ring

theorem finite_shift {t : K} (ht : t ≠ 0) (u : K) :
    diag t * lower u = lower (u/t) * diag t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, lower, mul_apply, Fin.sum_univ_two, ht]

theorem dual_shift {t : K} (ht : t ≠ 0) (u : K) :
    w * diag t⁻¹ * lower u = upper (-t*u) * (w * diag t⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, w, upper, lower, mul_apply, Fin.sum_univ_two]
  field_simp

def Equivariant (ψ : K → ℂ) (W : M K → ℂ) : Prop :=
  ∀ x g, W (upper x * g) = ψ x * W g

def dual (W : M K → ℂ) (t : Kˣ) : ℂ := W (w * diag (t:K)⁻¹)

def difference (W : M K → ℂ) (u : K) (g : M K) := W (g * lower u) - W g

theorem dual_difference {ψ : K → ℂ} {W : M K → ℂ} (h : Equivariant ψ W) (u : K) (t : Kˣ) :
    dual (difference W u) t = (ψ (-(t:K)*u)-1) * dual W t := by
  unfold dual difference
  rw [dual_shift t.ne_zero, h, sub_mul, one_mul]

/-- The inverse character and Mellin power on a compact subgroup of units
    are represented by a single multiplier b. Compact support enters
    through the local Kirillov test. -/
theorem unit_test [MeasurableSpace Kˣ] {μ : Measure Kˣ} {S : Set Kˣ}
    (hS : MeasurableSet S) (hpos : 0 < μ S) (hfin : μ S ≠ ⊤)
    {ψ : K → ℂ} {W : M K → ℂ} (h : Equivariant ψ W) {u : K}
    {p : ℂ} (hp : p ≠ 1) (hc : ∀ t ∈ S, ψ (-(t:K)*u) = p)
    {a b : Kˣ → ℂ} (hw : ∀ t, dual W t = S.indicator a t)
    (hb : ∀ t ∈ S, a t * b t = 1) :
    (∫ t, dual (difference W u) t * b t ∂μ) ≠ 0 := by
  have eq : (fun t => dual (difference W u) t * b t) = S.indicator (fun _ => p-1) := by
    funext t
    rw [dual_difference h, hw]
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem ht, hc t ht, mul_assoc, hb t ht, mul_one]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero, zero_mul]
  rw [eq, integral_indicator hS, setIntegral_const,
    ← Complex.coe_smul, smul_eq_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos hpos.ne' hfin).ne') (sub_ne_zero.mpr hp)

end QV.Angular.Weyl
