import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Positivity on each cyclic subgroup bounds values by the degree.
All Fourier coefficients here are unnormalized. -/
noncomputable section
open Finset
namespace QV.Divisor

variable {A : Type*} [AddCommGroup A] [Fintype A]
def coeff (f : A → ℂ) (χ : AddChar A ℂ) := ∑ j, f j * χ j
def Positive (f : A → ℂ) := ∀ χ, ∃ r : ℝ, 0 ≤ r ∧ coeff f χ = (r:ℂ)

theorem recover (f : A → ℂ) (x : A) :
    ∑ χ : AddChar A ℂ, coeff f χ * χ (-x) = f x * (Fintype.card A : ℂ) := by
  classical
  unfold coeff
  simp only [sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [mul_ite]

theorem local_bound {f : A → ℂ} (hf : Positive f) (x : A) : ‖f x‖ ≤ ‖f 0‖ := by
  choose r hr he using hf
  have hh : ‖∑ χ, coeff f χ‖ = ∑ χ, r χ := by
    simp_rw [he]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact sum_nonneg (fun i _ => hr i)
  have h0 := recover f 0
  simp only [neg_zero,AddChar.map_zero_eq_one,mul_one] at h0
  have hp : 0 < ‖(Fintype.card A:ℂ)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [← mul_le_mul_iff_left₀ hp,← norm_mul,← norm_mul,← recover f x,← h0,hh]
  apply norm_sum_le_of_le
  intro χ _
  rw [norm_mul,AddChar.norm_apply,mul_one,he,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hr _)]

variable {G : Type*} [Group G] [Finite G]

@[instance_reducible] def cyc (g : G) : CommGroup (Subgroup.zpowers g) where
  __ := (inferInstance : Group (Subgroup.zpowers g))
  mul_comm := by
    intro x y
    apply Subtype.ext
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp x.property
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp y.property
    change (x:G)*y = (y:G)*x
    rw [← hi,← hj,zpow_mul_comm]

def OnCycles (f : G → ℂ) : Prop :=
  ∀ g : G,
    letI := cyc g
    letI := Fintype.ofFinite (Subgroup.zpowers g)
    Positive (fun x : Additive (Subgroup.zpowers g) => f x.toMul.val)

theorem height {f : G → ℂ} (hf : OnCycles f) (g : G) : ‖f g‖ ≤ ‖f 1‖ := by
  let := cyc g
  let := Fintype.ofFinite (Subgroup.zpowers g)
  let x : Subgroup.zpowers g := ⟨g,Subgroup.mem_zpowers g⟩
  exact local_bound (hf g) (Additive.ofMul x)

end QV.Divisor
