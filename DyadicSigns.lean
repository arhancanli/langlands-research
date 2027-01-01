import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Dyadic

variable {k : Type*} [Field k]

/-- After extending scalars from F₂, the quadratic, cyclotomic sign and
real cyclotomic bits give three coordinates. Conjugation is (1,1,0). -/
def realKernel (k : Type*) [Field k] : Submodule k ((k × k × k) →ₗ[k] k) where
  carrier := {f | f (1,1,0) = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g hf hg
    exact (congrArg₂ (· + ·) hf hg).trans (add_zero _)
  smul_mem' := by
    intro a f hf
    change a • f (1,1,0) = 0
    rw [show f (1,1,0) = 0 from hf, smul_zero]

def character (u v : k) : (k × k × k) →ₗ[k] k where
  toFun := fun x => u * (x.1 - x.2.1) + v * x.2.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem character_real (u v : k) : character u v ∈ realKernel k := by
  change u * (1 - 1) + v * 0 = 0
  simp

theorem real_formula (f : realKernel k) (x y z : k) :
    f.val (x,y,z) = f.val (1,0,0) * (x-y) + f.val (0,0,1) * z := by
  have h : f.val (1,1,0) = 0 := f.property
  have he : (x,y,z) = (x-y) • ((1,0,0) : k × k × k) +
      y • ((1,1,0) : k × k × k) + z • ((0,0,1) : k × k × k) := by
    ext <;> simp
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, h]
  simp [mul_comm]

def realEquiv (k : Type*) [Field k] : realKernel k ≃ₗ[k] (k × k) where
  toFun f := (f.val (1,0,0), f.val (0,0,1))
  invFun x := ⟨character x.1 x.2, character_real _ _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x,y,z⟩
    exact (real_formula f x y z).symm
  right_inv := by
    rintro ⟨a,b⟩
    change (a * (1-0) + b * 0, a * (0-0) + b * 1) = _
    simp

theorem real_dimension (k : Type*) [Field k] :
    Module.finrank k (realKernel k) = 2 := by
  rw [(realEquiv k).finrank_eq, Module.finrank_prod]
  simp

theorem comparison_dimension (f : realKernel k) (x z : k) :
    f.val (x,x,z) = f.val (0,0,1) * z := by
  rw [real_formula]
  simp

theorem extra_direction (k : Type*) [Field k] :
    ∃ f : realKernel k, f.val (1,0,0) ≠ 0 ∧
      (∀ x z, f.val (x,x,z) = 0) ∧ f.val (0,0,0) = 0 := by
  refine ⟨⟨character 1 0, character_real _ _⟩, ?_⟩
  simp [character]

end QV.Dyadic
