import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The determinant quotient C/U is written additively. Y can be
infinite, since the Fourier transform uses only the quotient. -/
noncomputable section
open Finset
open scoped Classical
namespace QV.Packets

variable {C Y : Type*} [AddCommGroup C] [Fintype C]
  (δ : Y → C)

def twist (χ : AddChar C ℂ) (f : Y → ℂ) (y : Y) := χ (δ y) * f y
def project (f : Y → ℂ) (y : Y) :=
  (Fintype.card C : ℂ)⁻¹ * ∑ χ : AddChar C ℂ, twist δ χ f y

theorem project_apply (f : Y → ℂ) (y : Y) :
    project δ f y = if δ y = 0 then f y else 0 := by
  have hc : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [project,twist,← sum_mul,AddChar.sum_apply_eq_ite]
  split
  · rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  · rw [zero_mul,mul_zero]

theorem idempotent (f : Y → ℂ) : project δ (project δ f) = project δ f := by
  funext y
  rw [project_apply,project_apply]
  split <;> rfl

omit [Fintype C] in
theorem cell_invariant (χ : AddChar C ℂ) (f : Y → ℂ) (y : Y) (h : δ y = 0) :
    twist δ χ f y = f y := by simp [twist,h]

def restrictCell (f : Y → ℂ) (y : {y // δ y = 0}) := f y
def fromCell (g : {y // δ y = 0} → ℂ) (y : Y) :=
  if h : δ y = 0 then g ⟨y,h⟩ else 0

omit [Fintype C] in
theorem cell_left (g : {y // δ y = 0} → ℂ) :
    restrictCell δ (fromCell δ g) = g := by
  funext y
  simp [restrictCell, fromCell, y.property]

theorem cell_right (f : Y → ℂ) : fromCell δ (restrictCell δ f) = project δ f := by
  funext y
  rw [project_apply]
  by_cases h : δ y = 0 <;> simp [fromCell, restrictCell, h]

theorem cell_eq (f : Y → ℂ) :
    project δ f = f ↔ ∀ χ : AddChar C ℂ, twist δ χ f = f := by
  constructor
  · intro h χ
    rw [← h]
    funext y
    by_cases he : δ y = 0
    · exact cell_invariant δ χ _ y he
    · simp [twist,project_apply,he]
  · intro h
    have hc : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    funext y
    simp only [project,h,sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq]
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem commute_project (T : (Y → ℂ) →ₗ[ℂ] (Y → ℂ))
    (h : ∀ χ f, T (twist δ χ f) = twist δ χ (T f)) (f : Y → ℂ) :
    T (project δ f) = project δ (T f) := by
  have eq (g : Y → ℂ) : project δ g = (Fintype.card C : ℂ)⁻¹ •
      ∑ χ : AddChar C ℂ, twist δ χ g := by
    funext y
    simp [project]
  rw [eq,eq,map_smul,map_sum]
  simp_rw [h]

/-- On the determinant quotient take b(t) to be the pairing over
the fiber at t. This gives the inner product of the restrictions. -/
theorem pair_fourier (b : C → ℂ) :
    (∑ χ : AddChar C ℂ, (Fintype.card C : ℂ)⁻¹ * ∑ t, χ t * b t) = b 0 := by
  have hc : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_sum,sum_comm]
  simp only [← sum_mul,AddChar.sum_apply_eq_ite,ite_mul,zero_mul]
  simp [hc]

end QV.Packets
