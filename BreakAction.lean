import BreakSums
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Determinant

/-! Matrix realization of the two cubic inductions on their finite image.
The two unit coordinates are x=a and y=b-a²/2. -/

noncomputable section
namespace QV.Breaks
open ZMod AddChar

abbrev I₃ := Fin 3
abbrev V₃ := I₃ → ℂ

def rot (t : I₃) := (2:k)^t.val

theorem rot_add : ∀ i j, rot (i+j) = rot i * rot j := by decide
theorem rot_zero : rot 0 = 1 := by decide
theorem rot_inj : ∀ i j, 3 * rot i ^ 2 = 3 * rot j ^ 2 → i = j := by decide
theorem rot_sign : ∀ i j, 3 * rot i ≠ -(3 * rot j) := by decide

@[ext] structure Cubic where
  x : k
  y : k
  t : I₃

def op (g h : Cubic) : Cubic := ⟨g.x + rot g.t * h.x, g.y + rot g.t ^ 2 * h.y, g.t+h.t⟩

def rev (g : Cubic) : Cubic := ⟨-(rot (-g.t) * g.x), -(rot (-g.t)^2 * g.y), -g.t⟩

instance : Group Cubic where
  one := ⟨0,0,0⟩
  mul := op
  inv := rev
  mul_assoc g h l := by
    change op (op g h) l = op g (op h l)
    simp [op, rot_add, add_assoc, mul_add, mul_assoc, mul_pow]
  one_mul g := by
    change op ⟨0,0,0⟩ g = g
    simp [op,rot_zero]
  mul_one g := by
    change op g ⟨0,0,0⟩ = g
    simp [op]
  inv_mul_cancel g := by
    change op (rev g) g = ⟨0,0,0⟩
    simp [op,rev]

def phase (e : k) (g : Cubic) (i : I₃) := 3 * (rot i^2*g.y + e*rot i*g.x)

def act (e : k) (g : Cubic) : V₃ →ₗ[ℂ] V₃ where
  toFun v i := stdAddChar (phase e g i) * v (i+g.t)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' z v := by ext i; simp [mul_left_comm]

theorem phase_mul (e : k) (g h : Cubic) (i : I₃) :
    phase e (g*h) i = phase e g i + phase e h (i+g.t) := by
  change phase e (Cubic.mk (g.x + rot g.t * h.x) (g.y + rot g.t ^ 2 * h.y) _) i = _
  unfold phase
  simp only [rot_add]
  ring

def rep (e : k) : Representation ℂ Cubic V₃ where
  toFun g := act e g
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change stdAddChar (phase e (Cubic.mk 0 0 0) i) * v (i+0) = v i
    simp [phase]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change stdAddChar (phase e (g*h) i) * v (i+(g.t+h.t)) =
      stdAddChar (phase e g i) * (stdAddChar (phase e h (i+g.t)) * v (i+g.t+h.t))
    rw [phase_mul, map_add_eq_mul, add_assoc, mul_assoc]

theorem rep_apply (e : k) (g : Cubic) (v : V₃) (i : I₃) :
    rep e g v i = stdAddChar (phase e g i) * v (i+g.t) := rfl

end QV.Breaks
