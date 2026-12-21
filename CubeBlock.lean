import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra behind stationary phase on a ring with a square-zero ideal. -/
noncomputable section
namespace QV.Cube
variable {R : Type*} [CommRing R]
variable {I : Ideal R}

def Null (I : Ideal R) := ∀ a ∈ I, ∀ b ∈ I, a*b = 0

def lift (h : Null I) (a : I) : Rˣ :=
  Units.mkOfMulEqOne (1+a.val) (1-a.val) (by
    have ha := h a.val a.property a.val a.property
    linear_combination -ha)

@[simp] theorem lift_val (h : Null I) (a : I) : (↑(lift h a) : R) = 1+a.val := rfl

theorem lift_add (h : Null I) (a b : I) : lift h (a+b) = lift h a * lift h b := by
  apply Units.ext
  rw [Units.val_mul, lift_val, lift_val, lift_val]
  change 1 + (a.val+b.val) = _
  linear_combination -(h _ a.property _ b.property)

theorem lift_pair (h : Null I) (a b : I) :
    lift h a * lift h b * lift h (-(a+b)) = 1 := by
  rw [← lift_add, ← lift_add, add_neg_cancel]
  apply Units.ext
  simp

def translate (h : Null I) (x : Rˣ) (a : I) : Rˣ :=
  x * lift h ⟨↑x⁻¹ * a.val,I.mul_mem_left _ a.property⟩

@[simp] theorem translate_val (h : Null I) (x : Rˣ) (a : I) :
    (↑(translate h x a) : R) = ↑x + a.val := by
  unfold translate
  rw [Units.val_mul, lift_val, mul_add, mul_one, ← mul_assoc]
  simp

theorem stationary_product (h : Null I) (t : Rˣ) (a b : I) :
    translate h t a * translate h t b * translate h t (-(a+b)) = t^3 := by
  apply Units.ext
  simp only [Units.val_mul,translate_val,Units.val_pow_eq_pow_val]
  change (t.val+a.val)*(t.val+b.val)*(t.val+ -(a.val+b.val)) = _
  have ha := h _ a.property _ a.property
  have hb := h _ b.property _ b.property
  have hab := h _ a.property _ b.property
  linear_combination -(t.val+b.val)*ha - (t.val+a.val)*hb - t.val*hab

abbrev Triple (R : Type*) [CommRing R] := Rˣ × Rˣ × Rˣ

def product (v : Triple R) := v.1 * v.2.1 * v.2.2
def phase (v : Triple R) : R := v.1.val + v.2.1.val + v.2.2.val
def stationary (I : Ideal R) (v : Triple R) :=
  v.1.val - v.2.2.val ∈ I ∧ v.2.1.val - v.2.2.val ∈ I

def block (h : Null I) (t : Rˣ) (a b : I) : Triple R :=
  (translate h t a, translate h t b, translate h t (-(a+b)))

theorem block_phase (h : Null I) (t : Rˣ) (a b : I) :
    phase (block h t a b) = 3*t.val := by
  simp only [phase,block,translate_val]
  change (t.val+a.val)+(t.val+b.val)+(t.val+ -(a.val+b.val)) = _
  ring

theorem block_stat (h : Null I) (t : Rˣ) (a b : I) : stationary I (block h t a b) := by
  simp only [stationary,block,translate_val,add_sub_add_left_eq_sub]
  exact ⟨I.sub_mem a.property (-(a+b)).property,I.sub_mem b.property (-(a+b)).property⟩

def step (h : Null I) (a b : I) : Triple R :=
  (lift h a,lift h b,lift h (-(a+b)))

theorem product_step (h : Null I) (a b : I) (v : Triple R) :
    product (v * step h a b) = product v := by
  change v.1 * lift h a * (v.2.1 * lift h b) * (v.2.2 * lift h (-(a+b))) = _
  calc
    _ = product v * (lift h a * lift h b * lift h (-(a+b))) := by unfold product; ac_rfl
    _ = product v := by rw [lift_pair,mul_one]

theorem phase_step (h : Null I) (a b : I) (v : Triple R) :
    phase (v * step h a b) = phase v + (v.1.val-v.2.2.val)*a.val
      + (v.2.1.val-v.2.2.val)*b.val := by
  simp only [phase,step,Prod.fst_mul,Prod.snd_mul,Units.val_mul,lift_val]
  change v.1.val*(1+a.val) + v.2.1.val*(1+b.val) + v.2.2.val*(1+ -(a.val+b.val)) = _
  ring

end QV.Cube
