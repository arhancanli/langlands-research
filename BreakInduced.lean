import BreakIrred
import BreakDet

/-! Induced functions, their right translation action and the two sums. -/

noncomputable section
namespace QV.Breaks
open ZMod AddChar

def weighted (e : k) (g : Cubic) := stdAddChar (3*(g.y + e*g.x))

def induceVec (e : k) (v : V₃) (g : Cubic) := weighted e g * v g.t

def equivariant (e : k) (f : Cubic → ℂ) :=
  ∀ x y : k, ∀ g : Cubic, f (⟨x,y,0⟩ * g) = stdAddChar (3*(y+e*x)) * f g

theorem char_restrict (e a b : k) :
    weighted e ⟨a,b-4*a^2,0⟩ = stdAddChar (exponent e a b) := rfl

theorem normal_product (x y : k) (g : Cubic) :
    (⟨x,y,0⟩ : Cubic) * g = ⟨x+g.x,y+g.y,g.t⟩ := by
  change op _ _ = _
  simp [op,rot_zero]

theorem induced_equivariant (e : k) (v : V₃) : equivariant e (induceVec e v) := by
  intro x y g
  rw [normal_product]
  simp only [induceVec, weighted, ← mul_assoc, ← map_add_eq_mul]
  congr 2
  ring

def sectionVec (f : Cubic → ℂ) (i : I₃) := f ⟨0,0,i⟩

theorem section_induced (e : k) (v : V₃) : sectionVec (induceVec e v) = v := by
  funext i
  simp [sectionVec,induceVec,weighted]

theorem induced_section (e : k) (f : Cubic → ℂ) (h : equivariant e f) :
    induceVec e (sectionVec f) = f := by
  funext g
  have he := h g.x g.y ⟨0,0,g.t⟩
  rw [normal_product] at he
  simpa only [add_zero,induceVec,sectionVec,weighted] using he.symm

theorem right_translate (e : k) (g h : Cubic) (v : V₃) :
    induceVec e (rep e g v) h = induceVec e v (h*g) := by
  change induceVec _ _ _ = induceVec _ _ (op h g)
  simp only [induceVec,rep_apply,weighted,phase,op,← mul_assoc,← map_add_eq_mul]
  congr 2
  ring

theorem cubic_witness :
    (rep 1).IsIrreducible ∧ (rep (-1)).IsIrreducible ∧
    IsEmpty (Representation.Equiv (rep 1) (rep (-1))) ∧
    (∀ e g, LinearMap.det (rep e g) = 1) ∧
    (∀ w, lowSum w 1 = lowSum w (-1)) ∧
    (∀ (w : k → ℂ) (j : k), j ≠ 0 → w j ≠ 0 →
      highSum w j 1 = stdAddChar j⁻¹ * highSum w j (-1) ∧
      highSum w j 1 ≠ highSum w j (-1)) :=
  ⟨cubic_irreducible _,cubic_irreducible _,cubic_distinct,determinant_one,
   fun w => all_low w 1,fun w _ hj hw => ⟨high_ratio w hj,high_unequal w hj hw⟩⟩

end QV.Breaks
