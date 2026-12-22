import RigidInfinity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A complex gamma step and the local normalization of projectively integral
weights. The two translates are linked by the angular exponent. -/
noncomputable section
namespace QV.Rigidity
open Complex
open scoped ComplexConjugate

/-- Remove exponential factors from the gamma quotient and order the slots
so that the first has the greater real part. -/
def gammaCore (p q s : ℂ) := Gamma (1-s-q) / Gamma (s+p)

theorem complex_step (p q s : ℂ) (hp : s+p ≠ 0) (hq : s+q ≠ 0) :
    gammaCore p q (s+1) * (s+p) * (s+q) = -gammaCore p q s := by
  unfold gammaCore
  rw [show 1-(s+1)-q = -(s+q) by ring,show s+1+p = s+p+1 by ring,
      show 1-s-q = -(s+q)+1 by ring,Gamma_add_one _ hp,
      Gamma_add_one _ (neg_ne_zero.mpr hq)]
  by_cases h : Gamma (s+p) = 0
  · simp [h]
  field_simp

def integralWeight (x : ℂ) : Prop := ∃ m : ℤ, x = (m:ℂ)

theorem integral_add {x y : ℂ} (hx : integralWeight x) (hy : integralWeight y) :
    integralWeight (x+y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n,by simp⟩

theorem integral_neg {x : ℂ} (hx : integralWeight x) : integralWeight (-x) := by
  obtain ⟨m,rfl⟩ := hx
  exact ⟨-m,by simp⟩

theorem half_integral {x : ℂ} (h : integralWeight (x - (-conj x))) :
    ∃ m : ℤ, 2*x.re = (m:ℝ) := by
  obtain ⟨m,h⟩ := h
  have e := congrArg Complex.re h
  simp at e
  exact ⟨m,by linarith⟩

theorem choose_angular (m : ℤ) :
    ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∃ t : ℤ, m+a = 2*t :=
  ⟨m%2,Int.emod_two_eq_zero_or_one m,m/2 + m%2,by omega⟩

def change (a : ℤ) (y : ℝ) (b : Bool) (x : ℂ) : ℂ :=
  x - (y:ℂ)*I + if b then -(a:ℂ)/2 else (a:ℂ)/2

theorem normalize_one {x : ℂ} {m t a : ℤ} (h : 2*x.re = (m:ℝ))
    (e : m+a = 2*t) (b : Bool) : integralWeight (change a x.im b x) := by
  have hr : (m:ℝ)+a = 2*t := by exact_mod_cast e
  cases b
  · refine ⟨t,?_⟩
    apply Complex.ext <;> simp [change,div_ofNat_re,div_ofNat_im]
    linarith
  · refine ⟨t-a,?_⟩
    apply Complex.ext <;> simp [change,div_ofNat_re,div_ofNat_im]
    linarith

variable {ι : Type}

theorem common_residue (q : Weight ι ℂ)
    (h : ∀ b i j, integralWeight (q b i - q b j))
    (ha : ∀ i, integralWeight (q true i - q false i)) (i₀ : ι) (b : Bool) (i : ι) :
    integralWeight (q b i - q false i₀) := by
  cases b
  · exact h _ _ _
  · rw [← sub_add_sub_cancel (q true i) (q false i) (q false i₀)]
    exact integral_add (ha i) (h _ _ _)

theorem integral_translate (q : Weight ι ℂ)
    (h : ∀ b i j, integralWeight (q b i - q b j))
    (ha : ∀ i, integralWeight (q true i - q false i))
    (i₀ : ι) (hu : ∃ j, q true j = -conj (q false i₀)) :
    ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∃ y : ℝ, ∀ b i,
       integralWeight (change a y b (q b i)) := by
  obtain ⟨j,hj⟩ := hu
  have hc := integral_neg (common_residue q h ha i₀ true j)
  rw [neg_sub,hj] at hc
  obtain ⟨m,hm⟩ := half_integral hc
  obtain ⟨a,he,t,ht⟩ := choose_angular m
  refine ⟨a,he,(q false i₀).im,fun b i => ?_⟩
  have hr := integral_add (common_residue q h ha i₀ b i) (normalize_one hm ht b)
  convert hr using 1
  unfold change
  abel

theorem translate_injective {p : ι → ℂ} (hp : Function.Injective p)
    (a : ℤ) (y : ℝ) (b : Bool) : Function.Injective (fun i => change a y b (p i)) := by
  intro i j h
  exact hp (sub_left_inj.mp (add_right_cancel h))

open scoped Classical in
theorem regular_normalize [Fintype ι] {p q : Weight ι ℂ} (he : factor p = factor q)
    (hp : ∀ b, Function.Injective (p b))
    (hi : ∀ b i j, integralWeight (p b i - p b j))
    (ha : ∀ i, integralWeight (q true i - q false i))
    (i₀ : ι) (hu : ∃ j, q true j = -conj (q false i₀)) :
    ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∃ y : ℝ, ∀ b,
      Function.Injective (fun i => change a y b (q b i)) ∧
      ∀ i, integralWeight (change a y b (q b i)) := by
  obtain ⟨a,he',y,h⟩ :=
    integral_translate q (transfer_differences he _ hi) ha i₀ hu
  exact ⟨a,he',y,fun b => ⟨translate_injective (regular_transfer he hp b) a y b,h b⟩⟩

end QV.Rigidity
