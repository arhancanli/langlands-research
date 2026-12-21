import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Action.Defs

/-! Passing from local quotient lines on a free transitive orbit to one
chosen fiber. No evaluation of a rational intertwiner at a pole is used. -/
noncomputable section
namespace QV.Cyclic

variable {K H B V : Type*} [Field K] [Group H] [MulAction H B]
    [AddCommGroup V] [Module K V]

def compatible (u : H → B → V ≃ₗ[K] V) : Submodule K (B → V) where
  carrier := {f | ∀ g x, f (g • x) = u g x (f x)}
  zero_mem' := fun g x => (map_zero (u g x)).symm
  add_mem' := by
    intro f g hf hg a x
    rw [Pi.add_apply, Pi.add_apply, map_add, hf a, hg a]
  smul_mem' := by
    intro b f hf a x
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf a]

def value (u : H → B → V ≃ₗ[K] V) (x : B) : compatible u →ₗ[K] V where
  toFun f := f.val x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem value_injective (u : H → B → V ≃ₗ[K] V) (x : B)
    (tr : Function.Surjective fun g : H => g • x) :
    Function.Injective (value u x) := by
  intro f g he
  change f.val x = g.val x at he
  apply Subtype.ext
  funext y
  obtain ⟨h, rfl⟩ := tr y
  rw [f.property h x, g.property h x, he]

theorem value_surjective (u : H → B → V ≃ₗ[K] V) (x : B)
    (free : Function.Injective fun g : H => g • x)
    (tr : Function.Surjective fun g : H => g • x)
    (unit : ∀ v, u 1 x v = v)
    (coc : ∀ h g v, u (h*g) x v = u h (g • x) (u g x v)) :
    Function.Surjective (value u x) := by
  intro v
  choose k hk using tr
  change ∀ b, k b • x = b at hk
  have hu : k x = 1 := free (by simpa using hk x)
  have f : (fun y => u (k y) x v) ∈ compatible u := by
    intro g y
    have e : k (g • y) = g * k y := by
      apply free
      change k (g • y) • x = (g * k y) • x
      rw [hk, mul_smul, hk]
    change u (k (g • y)) x v = _
    rw [e, coc, hk]
  refine ⟨⟨_, f⟩, ?_⟩
  change u (k x) x v = v
  rw [hu, unit]

theorem free_orbit_equiv (u : H → B → V ≃ₗ[K] V) (x : B)
    (tor : Function.Bijective fun g : H => g • x)
    (unit : ∀ v, u 1 x v = v)
    (coc : ∀ h g v, u (h*g) x v = u h (g • x) (u g x v)) :
    ∃ e : compatible u ≃ₗ[K] V, ∀ f, e f = f.val x :=
  ⟨LinearEquiv.ofBijective (value u x)
    ⟨value_injective u x tor.2, value_surjective u x tor.1 tor.2 unit coc⟩, fun _ => rfl⟩

end QV.Cyclic
