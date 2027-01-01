import CoprimeRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace QV.Coprime
open Matrix

variable {m : ℕ} [Fact m.Prime] {k : Type*} [Field k]

theorem cycle_transitive (s : ZMod m) (hs : s ≠ 0) (i : ZMod m) :
    ∃ t : ℕ, t • s = i := by
  refine ⟨(i / s).val, ?_⟩
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hs]

theorem shift_apply (d x : ZMod m → k) (s i : ZMod m) :
    (weightedShift d s).mulVec x i = d i * x (i+s) := by
  simp [Matrix.mulVec,dotProduct,weightedShift]

/-- For a nonzero shift of prime length, evaluation at zero is
injective on every eigenspace. Semisimple such matrices have simple
spectrum, independently of the nonzero row multipliers. -/
theorem eigen_coordinate (d : ZMod m → k) (hd : ∀ i, d i ≠ 0)
    (s : ZMod m) (hs : s ≠ 0) (a : k) (x y : ZMod m → k)
    (hx : (weightedShift d s).mulVec x = a • x)
    (hy : (weightedShift d s).mulVec y = a • y)
    (h0 : x 0 = y 0) : x = y := by
  have step (i : ZMod m) (hi : x i = y i) : x (i+s) = y (i+s) := by
    apply mul_left_cancel₀ (hd i)
    rw [← shift_apply, ← shift_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,hi]
  funext i
  obtain ⟨t,rfl⟩ := cycle_transitive s hs i
  induction t with
  | zero => simpa using h0
  | succ t ih => rw [succ_nsmul]; exact step _ ih

end QV.Coprime
