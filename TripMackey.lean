import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi

noncomputable section
namespace QV.Trial

/-! Restricting the induced model to a second subgroup.
A function at one double coset is specified on D. The covariance relation
uses h * r * d = r * e, equivalently h = r * (e * d⁻¹) * r⁻¹. -/

variable {G H D J V k : Type*} [Group G] [Group H] [Group D]
    [Field k] [AddCommGroup V] [Module k V]

structure Reps (l : H →* G) (d : D →* G) (r : J → G) : Prop where
  cover : ∀ g : G, ∃ (i : J) (h : H) (x : D), g = l h * r i * d x
  unique : ∀ (i j : J) (h : H) (x y : D), l h * r i * d x = r j * d y → i = j

variable (l : H →* G) (d : D →* G) (r : J → G) (π : H →* Module.End k V)

def sections : Submodule k (G → V) where
  carrier := {f | ∀ h g, f (l h * g) = π h (f g)}
  zero_mem' := by intro h g; simp
  add_mem' := by
    intro f t hf ht h g
    simp only [Pi.add_apply, map_add, hf h g, ht h g]
  smul_mem' := by
    intro c f hf h g
    simp only [Pi.smul_apply, map_smul, hf h g]

def pieces : Submodule k (J → D → V) where
  carrier := {w | ∀ i h x y, l h * r i * d x = r i * d y → w i y = π h (w i x)}
  zero_mem' := by intro i h x y hxy; simp
  add_mem' := by
    intro f t hf ht i h x y hxy
    simp only [Pi.add_apply,map_add,hf i h x y hxy,ht i h x y hxy]
  smul_mem' := by
    intro c f hf i h x y hxy
    simp only [Pi.smul_apply,map_smul,hf i h x y hxy]

def evaluate : sections l π →ₗ[k] pieces l d r π where
  toFun f := ⟨fun i x => f.val (r i * d x), by
    intro i h x y hxy
    change f.val (r i * d y) = π h (f.val (r i * d x))
    rw [← hxy,mul_assoc]
    exact f.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective (a : Reps l d r) :
    Function.Injective (evaluate l d r π) := by
  intro f t e
  apply Subtype.ext
  funext g
  obtain ⟨i,h,x,rfl⟩ := a.cover g
  have he : f.val (r i * d x) = t.val (r i * d x) :=
    congrFun (congrFun (congrArg Subtype.val e) i) x
  rw [mul_assoc, f.property h _, t.property h _, he]

theorem piece_consistent (a : Reps l d r) (w : pieces l d r π)
    (i j : J) (h t : H) (x y : D)
    (he : l h * r i * d x = l t * r j * d y) :
    π h (w.val i x) = π t (w.val j y) := by
  have e : l (t⁻¹ * h) * r i * d x = r j * d y := by
    rw [map_mul, map_inv, mul_assoc, mul_assoc, ← mul_assoc (l h), he,
        mul_assoc (l t),inv_mul_cancel_left]
  have eij := a.unique _ _ _ _ _ e
  subst j
  rw [w.property i (t⁻¹*h) x y e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

theorem eval_surjective (a : Reps l d r) :
    Function.Surjective (evaluate l d r π) := by
  intro w
  choose i h x he using a.cover
  let f (g : G) := π (h g) (w.val (i g) (x g))
  have readout (j : J) (t : H) (y : D) :
      f (l t * r j * d y) = π t (w.val j y) := by
    exact piece_consistent l d r π a w _ _ _ _ _ _ (he _).symm
  have mem : f ∈ sections l π := by
    intro t g
    calc
      f (l t * g) = f (l (t * h g) * r (i g) * d (x g)) := by
        congr 1
        calc
          _ = l t * (l (h g) * r (i g) * d (x g)) := congrArg (l t * ·) (he g)
          _ = _ := by simp only [map_mul, mul_assoc]
      _ = π t (f g) := by rw [readout,map_mul,Module.End.mul_apply]
  refine ⟨⟨f,mem⟩,?_⟩
  apply Subtype.ext
  funext j y
  change f (r j * d y) = w.val j y
  simpa using readout j 1 y

def doubleCosetEquiv (a : Reps l d r) :
    sections l π ≃ₗ[k] pieces l d r π :=
  LinearEquiv.ofBijective (evaluate l d r π)
    ⟨eval_injective l d r π a, eval_surjective l d r π a⟩

theorem right_translation (a : Reps l d r)
    (f t : sections l π) (y : D) (h : ∀ g, t.val g = f.val (g * d y))
    (i : J) (x : D) :
    (doubleCosetEquiv l d r π a t).val i x =
      (doubleCosetEquiv l d r π a f).val i (x * y) := by
  change t.val (r i * d x) = f.val (r i * d (x*y))
  rw [h,map_mul,mul_assoc]

end QV.Trial
