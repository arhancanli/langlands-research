import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Set.Finite.Lattice

noncomputable section
namespace QV.Equalize

open Matrix Set
open scoped Kronecker

variable {R I J α : Type*} [CommSemiring R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def pickBlock (j : J) (A : Matrix (I × J) (I × J) R) : Matrix I I R :=
  A.submatrix (fun i => (i,j)) (fun i => (i,j))

theorem cancel_aux (j : J) (A : Matrix I I R) (B C : Matrix J J R)
    (inv : B * C = 1) :
    pickBlock j ((A ⊗ₖ B) * ((1 : Matrix I I R) ⊗ₖ C)) = A := by
  rw [← mul_kronecker_mul, mul_one, inv]
  ext i k
  simp [pickBlock]

/-- Finite image descends from the tensor even over a non-domain.
The auxiliary inverse is fixed only up to finitely many choices. -/
theorem tensor_finite (j : J) (A : α → Matrix I I R)
    (B C : α → Matrix J J R) (inv : ∀ g, B g * C g = 1)
    (aux : (range C).Finite) (tensor : (range (fun g => A g ⊗ₖ B g)).Finite) :
    (range A).Finite := by
  let f : Matrix (I × J) (I × J) R × Matrix J J R → Matrix I I R :=
    fun q => pickBlock j (q.1 * ((1 : Matrix I I R) ⊗ₖ q.2))
  refine ((tensor.prod aux).image f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨(A g ⊗ₖ B g,C g), ⟨⟨g,rfl⟩, ⟨g,rfl⟩⟩, cancel_aux j _ _ _ (inv g)⟩

theorem descend_finite_index {G H T : Type*} [Group G] [Group H] [Monoid T]
    (ρ : G →* T) (f : H →* G) (s : Set G) (fin : s.Finite)
    (cosets : ∀ g, ∃ u ∈ s, ∃ h, g = u * f h)
    (base : (range (ρ ∘ f)).Finite) : (range ρ).Finite := by
  refine (((fin.image ρ).prod base).image (fun q => q.1 * q.2)).subset ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,hu,h,rfl⟩ := cosets g
  exact ⟨(ρ u,ρ (f h)), ⟨⟨u,hu,rfl⟩,⟨h,rfl⟩⟩, (map_mul ρ _ _).symm⟩

end QV.Equalize
