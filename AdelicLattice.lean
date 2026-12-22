import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

noncomputable section
namespace QV.Adelic

open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  (R : Subring F)

def IntegralEntries (A : Matrix ι ι F) : Prop := ∀ i j, A i j ∈ R

theorem integral_det {A : Matrix ι ι F} (h : IntegralEntries R A) : A.det ∈ R := by
  let B : Matrix ι ι R := Matrix.of fun i j => ⟨A i j, h i j⟩
  have e : R.subtype.mapMatrix B = A := by ext; rfl
  have he := R.subtype.map_det B
  rw [e] at he
  exact he ▸ B.det.property

theorem matrix_unit (X Y : Matrix ι ι F) (i j a b : ι) :
    (X * Matrix.single i j (1 : F) * Y) a b = X a i * Y j b := by
  rw [mul_apply, Finset.sum_eq_single j]
  · rw [mul_single_apply_same, mul_one]
  · intro t _ ht
    rw [mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
  · simp

theorem integral_normalizer_power (X Y : Matrix ι ι F) (hY : Y.det = 1)
    (h : ∀ i j, IntegralEntries R (X * Matrix.single i j (1 : F) * Y)) (a i : ι) :
    X a i ^ Fintype.card ι ∈ R := by
  have hE : IntegralEntries R (X a i • Y) := by
    intro j b
    change X a i * Y j b ∈ R
    rw [← matrix_unit X Y i j a b]
    exact h i j a b
  simpa only [det_smul, hY, mul_one] using integral_det R hE

/-- It suffices that conjugating the full matrix order stays integral
and the inverse has determinant one. -/
theorem integral_normalizer [IsIntegrallyClosedIn R F]
    (X Y : Matrix ι ι F) (hY : Y.det = 1)
    (h : ∀ i j, IntegralEntries R (X * Matrix.single i j (1 : F) * Y)) :
    IntegralEntries R X := by
  intro a i
  let : Nonempty ι := ⟨a⟩
  have hp := integral_normalizer_power R X Y hY h a i
  have hi : IsIntegral R (X a i ^ Fintype.card ι) :=
    (isIntegral_algebraMap (R := R) (A := F) (x := (⟨_, hp⟩ : R)))
  obtain ⟨y,hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    Fintype.card_pos hi
  exact hy ▸ y.property

end QV.Adelic
