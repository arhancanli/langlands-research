import CubeParam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite additive orthogonality, with the exact surviving phase. -/
noncomputable section
open Finset
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R] {I : Ideal R}

def MaxNull (I : Ideal R) := ∀ x : R, (∀ a ∈ I, x*a=0) → x ∈ I

def Dual (I J : Ideal R) := ∀ x : R, (∀ a ∈ I, x*a=0) ↔ x ∈ J

theorem self_dual (h : Null I) (ha : MaxNull I) : Dual I I :=
  fun x => ⟨ha x,h x⟩

variable {J : Ideal R}
theorem char_orth {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive)
    (ha : Dual I J) (x : R) : (∀ a : I, ψ (x*a.val)=1) ↔ x ∈ J := by
  constructor
  · intro hx
    apply (ha x).mp
    intro a h₁
    by_contra he
    apply hp he
    ext y
    change ψ (x*a*y) = 1
    rw [mul_assoc]
    exact hx ⟨a*y, I.mul_mem_right y h₁⟩
  · intro hx a
    rw [(ha x).mpr hx _ a.property, AddChar.map_zero_eq_one]

variable [Fintype I] {ψ : AddChar R ℂ}

theorem sum_orth (hp : ψ.IsPrimitive) (ha : Dual I J) (x : R) :
    ∑ a : I, ψ (x*a.val) = if x ∈ J then (Fintype.card I : ℂ) else 0 := by
  by_cases he : x ∈ J
  · rw [ite_eq_left he]
    simp [(char_orth hp ha x).mpr he]
  rw [ite_eq_right he]
  have hn := mt (char_orth hp ha x).mp he
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  have hs := Equiv.sum_comp (Equiv.addLeft b) (fun a : I => ψ (x*a.val))
  change (∑ a : I, ψ (x*(b+a).val)) = ∑ a : I, ψ (x*a.val) at hs
  simp only [Submodule.coe_add,mul_add,AddChar.map_add_eq_mul,
    ← Finset.mul_sum] at hs
  exact eq_zero_of_mul_eq_self_left hb hs

theorem average_phase (hp : ψ.IsPrimitive) (h : Null I) (ha : Dual I J) (v : Triple R) :
    ∑ a : I, ∑ b : I, ψ (phase (v * step h a b)) =
       if stationary J v then (Fintype.card I : ℂ)^2 * ψ (phase v) else 0 := by
  simp only [phase_step,AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_orth hp ha, sum_orth hp ha]
  unfold stationary
  split_ifs <;> grind

variable [Fintype R]

def complete (ψ : AddChar R ℂ) (z : Rˣ) :=
   ∑ v : Triple R, if product v=z then ψ (phase v) else 0

omit [Fintype I] in
theorem shift_sum (ψ : AddChar R ℂ) (h : Null I) (a b : I) (z : Rˣ) :
    ∑ v : Triple R, (if product v=z then ψ (phase (v*step h a b)) else 0) =
      complete ψ z := by
  unfold complete
  refine Fintype.sum_equiv (Equiv.mulRight (step h a b)) _ _ fun v => ?_
  change _ = (if product (v*step h a b)=z then ψ (phase (v*step h a b)) else 0)
  rw [product_step]

theorem stationary_orth (hp : ψ.IsPrimitive) (h : Null I) (ha : Dual I J) (z : Rˣ) :
    complete ψ z = ∑ v : Triple R, if product v=z ∧ stationary J v then ψ (phase v) else 0 := by
  have hc : (Fintype.card I : ℂ)^2 ≠ 0 := by
    have h₁ := Fintype.card_pos (α:=I)
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr h₁.ne')
  apply mul_left_cancel₀ hc
  calc
    _ = ∑ a : I, ∑ b : I, ∑ v : Triple R,
         (if product v=z then ψ (phase (v*step h a b)) else 0) := by
      simp only [shift_sum, sum_const,card_univ,nsmul_eq_mul]
      ring
    _ = ∑ v : Triple R, ∑ a : I, ∑ b : I,
         (if product v=z then ψ (phase (v*step h a b)) else 0) := by
      conv_lhs => arg 2; ext; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases he : product v=z
      · simp only [he, ite_true, true_and,average_phase hp h ha]
        split <;> simp
      · simp [he]

theorem even_conductor {d : R} (hp : ψ.IsPrimitive) (h : Null I) (ha : MaxNull I)
    (hd : d*3=1) (z : Rˣ) :
    complete ψ z = (Fintype.card I : ℂ)^2 *
       ∑ t : Rˣ, (if t^3=z then ψ (3*t.val) else 0) := by
  rw [stationary_orth hp h (self_dual h ha),stationary_sum h hd]

end QV.Cube
