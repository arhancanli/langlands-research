import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Mellin transforms of the normalized Hecke recurrence.
    Write f(y) = y^(m+1) D F(0,y), so the Mellin argument is 2s-2. -/

noncomputable section
open Filter Asymptotics MeasureTheory Set
open scoped Topology
namespace QV.Angular

structure PrimeData where
  P : ℝ
  gt : 1 < P
  α : ℂ
  β : ℂ
  η : ℂ
  prod : α * β = 1
  unitA : ‖α‖ = 1
  unitB : ‖β‖ = 1
  unitE : ‖η‖ = 1

def shift (s : ℂ) : ℂ := 2 * s - 2
lemma diff_shift : Differentiable ℂ shift :=
  ((differentiable_const (2 : ℂ)).mul differentiable_id).sub (differentiable_const _)

namespace PrimeData
variable (d : PrimeData)
theorem pos : 0 < d.P := zero_lt_one.trans d.gt

def symbol (s : ℂ) : ℂ :=
  d.α + d.β - d.η * (d.P : ℂ) ^ (-shift s) - d.η⁻¹ * (d.P : ℂ) ^ (shift s)

def defect (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (d.α + d.β) • f x - d.η • f (d.P * x) - d.η⁻¹ • f (d.P⁻¹ * x)

theorem diff_symbol : Differentiable ℂ d.symbol := by
  have hp : (d.P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.pos.ne'
  exact ((differentiable_const _).sub
    ((differentiable_const _).mul (diff_shift.neg.const_cpow (.inl hp)))).sub
      ((differentiable_const _).mul (diff_shift.const_cpow (.inl hp)))

theorem factor (s : ℂ) :
    let z := d.η * (d.P : ℂ) ^ (-shift s)
    z * d.symbol s = -(z - d.α) * (z - d.β) := by
  have he : d.η ≠ 0 := norm_ne_zero_iff.mp (d.unitE ▸ one_ne_zero : ‖d.η‖ ≠ 0)
  have hp : (d.P : ℂ) ^ (shift s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr d.pos.ne'))
  dsimp [symbol]
  rw [Complex.cpow_neg]
  have hi : d.η * ((d.P : ℂ) ^ shift s)⁻¹ * (d.η⁻¹ * (d.P : ℂ) ^ shift s) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ he, inv_mul_cancel₀ hp, one_mul]
  linear_combination d.prod - hi

theorem zero_line {s : ℂ} (h : d.symbol s = 0) : s.re = 1 := by
  have eq := d.factor s
  dsimp only at eq
  rw [h, mul_zero, eq_comm, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero] at eq
  have hn : ‖d.η * (d.P : ℂ) ^ (-shift s)‖ = 1 := by
    rcases eq with ha | hb
    · rw [ha, d.unitA]
    · rw [hb, d.unitB]
  rw [norm_mul, d.unitE, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos d.pos,
    ← Real.rpow_zero d.P, Real.rpow_right_inj d.pos d.gt.ne'] at hn
  simp [shift] at hn
  linarith

private theorem transform_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (fun x ↦ f x - g x) s = mellin f s - mellin g s := by
  simp only [mellin, smul_sub]
  exact integral_sub hf hg

private theorem converges_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    MellinConvergent (fun x ↦ f x - g x) s := by
  simp only [MellinConvergent, smul_sub]
  exact Integrable.sub hf hg

theorem transform {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f (shift s)) :
    mellin (d.defect f) (shift s) = d.symbol s * mellin f (shift s) := by
  have h₀ := hf.const_smul (d.α + d.β)
  have h₁ := ((MellinConvergent.comp_mul_left d.pos).mpr hf).const_smul d.η
  have h₂ := ((MellinConvergent.comp_mul_left (inv_pos.mpr d.pos)).mpr hf).const_smul d.η⁻¹
  unfold defect symbol
  rw [transform_sub (converges_sub h₀ h₁) h₂, transform_sub h₀ h₁,
      mellin_const_smul, mellin_const_smul, mellin_const_smul,
      mellin_comp_mul_left _ _ d.pos, mellin_comp_mul_left _ _ (inv_pos.mpr d.pos),
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg d.pos.le,
      Complex.cpow_neg, inv_inv]
  simp only [smul_eq_mul]
  ring

end PrimeData

structure Rapid (f : ℝ → ℂ) : Prop where
  localInt : LocallyIntegrableOn f (Ioi 0)
  top : ∀ a : ℝ, f =O[atTop] fun y => y ^ (-a)
  bottom : ∀ b : ℝ, f =O[𝓝[>] 0] fun y => y ^ (-b)

theorem Rapid.entire {f : ℝ → ℂ} (hf : Rapid f) :
    Differentiable ℂ (fun s => mellin f (shift s)) := by
  refine Differentiable.comp (g := mellin f) ?_ diff_shift
  intro u
  exact mellin_differentiableAt_of_isBigO_rpow hf.localInt
    (hf.top (u.re + 1)) (by linarith) (hf.bottom (u.re - 1)) (by linarith)

end QV.Angular
