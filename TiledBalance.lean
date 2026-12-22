import Mathlib.Data.Int.Basic
import Mathlib.Data.Sum.Basic

noncomputable section
namespace QV.Tiled

/-! Given an exact tiling, reflect the interval and append it.
Every row supplies one translate in each orientation, including
arbitrary irregular distances within a row. -/
variable {B A : Type*}

def exactInterval (f : B → ℤ) (m : ℤ) : Prop :=
  Function.Injective f ∧ ∀ z, (∃ i, f i = z) ↔ 0 ≤ z ∧ z < m

def mirror (m : ℤ) (f : B → ℤ) : B ⊕ B → ℤ :=
  Sum.elim f (fun i => 2*m-1-f i)

theorem image_in_range {m : ℤ} {f : B → ℤ} (h : exactInterval f m) (i : B) :
    0 ≤ f i ∧ f i < m := (h.2 _).mp ⟨i,rfl⟩

theorem double_interval (f : B → ℤ) (m : ℤ) (h : exactInterval f m) :
    exactInterval (mirror m f) (2*m) := by
  constructor
  · intro x y e
    rcases x with x|x <;> rcases y with y|y <;>
      have hx := image_in_range h x <;> have hy := image_in_range h y <;>
        simp only [mirror,Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (h.1 e)
    · omega
    · omega
    · exact congrArg Sum.inr (h.1 (by omega))
  · intro z
    constructor
    · rintro ⟨i,rfl⟩
      rcases i with i|i <;> have hi := image_in_range h i <;>
        simp only [mirror,Sum.elim_inl,Sum.elim_inr] <;> omega
    · intro hz
      by_cases hz' : z < m
      · obtain ⟨i,e⟩ := (h.2 z).mpr (by omega)
        exact ⟨Sum.inl i, e⟩
      · obtain ⟨i,e⟩ := (h.2 (2*m-1-z)).mpr (by omega)
        exact ⟨Sum.inr i, show 2*m-1-f i = z by omega⟩

theorem balance_rows (m w : ℤ) (a : A → ℤ) (t : ℤ) :
    (∀ x, 2*m-1-(t+a x) = (2*m-1-t-w)+(w-a x)) ∧
    (∀ x, 2*m-1-(t+(w-a x)) = (2*m-1-t-w)+a x) := by
  constructor <;> intro x <;> omega

theorem complementary_shift (m w t : ℤ) (a : A → ℤ) :
    (∀ x, (w-a x)+(m-1-w-t) = m-1-(a x+t)) ∧
      t+(m-1-w-t) = m-1-w := by
  constructor
  · intro x; omega
  · omega

end QV.Tiled
