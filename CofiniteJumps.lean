import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Basic

noncomputable section
namespace QV.Cofinite

/-! A locally split induction can exchange the two summands at
different embeddings of the same local field. The sign chosen at
one embedding fixes the opposite sign at the conjugate embedding. -/

open Function

def shift (D : ℤ) (s : Bool) := if s then D else -D

def doubled {I : Type*} (D : ℤ) (s : Bool) (a : I → ℤ) (x : Bool × I) :=
  a x.2 + shift D (s ^^ x.1)

variable {I : Type*} (D : ℤ) (a b : I → ℤ) (s : Bool)

theorem reflected (w : ℤ) (h : ∀ i, b i = w - a i) (x : Bool × I) :
    doubled D (!s) b x = w - doubled D s a x := by
  obtain ⟨u,i⟩ := x
  cases s <;> cases u <;> simp [doubled,shift,h] <;> omega

theorem low (bound : ∀ i j, a i - a j < 2 * D) (i j : I) :
    doubled D false a (false,i) < doubled D false a (true,j) := by
  simp [doubled,shift]
  have := bound i j
  omega

theorem high (bound : ∀ i j, a i - a j < 2 * D) (i j : I) :
    doubled D true a (true,i) < doubled D true a (false,j) := by
  exact low D a bound i j

theorem regular (ha : Injective a) (bound : ∀ i j, a i - a j < 2 * D) :
    Injective (doubled D s a) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have h₁ := bound i j
  have h₂ := bound j i
  cases s <;> cases x <;> cases y <;> simp [doubled,shift] at h ⊢ <;>
    first | omega | exact ha (by omega)

theorem reindex (s t x : Bool) (i : I) :
    doubled D s a ((s ^^ t) ^^ x,i) = doubled D t a (x,i) := by
  cases s <;> cases t <;> cases x <;> rfl

theorem dual_bound (w : ℤ) (h : ∀ i, b i = w - a i)
    (bound : ∀ i j, a i - a j < 2 * D) (i j : I) : b i - b j < 2 * D := by
  rw [h,h]
  have := bound j i
  omega

theorem dual_regular (w : ℤ) (h : ∀ i, b i = w - a i)
    (ha : Injective a) (bound : ∀ i j, a i - a j < 2 * D) :
    Injective (doubled D (!s) b) := by
  apply regular _ _ _ _ (dual_bound _ _ _ _ h bound)
  intro i j e
  rw [h,h] at e
  exact ha (by omega)

end QV.Cofinite
