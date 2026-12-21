import CubePower

/-! Exact discarding of non-stationary units in a linear plus cubic phase.
The linear and cubic coefficients are allowed to be nonunits. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] {I J : Ideal R}

def phase1 (A T x : R) := A*x+T*x^3
def deriv1 (A T x : R) := A+3*T*x^2

theorem phase_linear (h : Null J) (A T x : R) (a : J) :
    phase1 A T (x+a.val) = phase1 A T x + deriv1 A T x * a.val := by
  unfold phase1 deriv1
  linear_combination T*(3*x+a.val)*(h _ a.property _ a.property)

variable [Fintype R] {ψ : AddChar R ℂ}

def wave (ψ : AddChar R ℂ) (A T : R) :=
    ∑ x : Rˣ, ψ (phase1 A T x.val)

def critical (I : Ideal R) (A T : R) :=
    univ.filter (fun x : Rˣ => deriv1 A T x.val ∈ I)

theorem wave_shift (ψ : AddChar R ℂ) (h : Null J) (A T : R) (a : J) :
    ∑ x : Rˣ, ψ (phase1 A T (x.val+a.val)) = wave ψ A T := by
  have hi : Function.Injective (fun x : Rˣ => translate h x a) := by
    intro x y he
    apply Units.ext
    simpa only [translate_val,add_left_inj] using congrArg Units.val he
  unfold wave
  refine Fintype.sum_bijective _ ⟨hi,Finite.surjective_of_injective hi⟩ _ _ fun x => ?_
  rw [translate_val]

theorem wave_critical (hp : ψ.IsPrimitive) (h : Null J) (hd : Dual J I)
    (A T : R) :
    wave ψ A T = ∑ x ∈ critical I A T, ψ (phase1 A T x.val) := by
  let _ : Fintype J := Fintype.ofFinite _
  have hj : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_right_cancel₀ hj
  calc
    _ = ∑ a : J, ∑ x : Rˣ, ψ (phase1 A T (x.val+a.val)) := by
      simp only [wave_shift ψ h,sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm,critical,sum_filter,sum_mul]
      apply sum_congr rfl
      intro x _
      simp_rw [phase_linear h,AddChar.map_add_eq_mul,← mul_sum,sum_orth hp hd]
      split <;> simp

theorem wave_size (hp : ψ.IsPrimitive) (h : Null J) (hd : Dual J I)
    (A T : R) : ‖wave ψ A T‖ ≤ ((critical I A T).card : ℝ) := by
  rw [wave_critical hp h hd]
  exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])

end QV.Cube
