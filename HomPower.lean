import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Homogeneous

/- A cyclic cover that is prime to both the weight and
the two coefficient characteristics. No assumption on gcd(w,p). -/
variable {F : Type*} [Field F]

def auxDeg (w p l : ℕ) := w * p * l + 1

theorem auxiliary_large {w p l : ℕ} (hw : 0 < w) (hp : 0 < p) (hl : 0 < l) :
    1 < auxDeg w p l := Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos hw hp) hl)

theorem root_power_inverse {w p l : ℕ} {x : F}
    (h : x ^ auxDeg w p l = 1) :
    (x ^ w) ^ (p * l) * x = 1 := by
  rw [← pow_mul, ← Nat.mul_assoc, ← pow_succ]
  exact h

theorem weight_faithful {w p l : ℕ} {x y : F}
    (hx : x ^ auxDeg w p l = 1) (hy : y ^ auxDeg w p l = 1)
    (he : x ^ w = y ^ w) : x = y := by
  have u := root_power_inverse hx
  have v := root_power_inverse hy
  rw [he] at u
  have hn : (y ^ w) ^ (p*l) ≠ 0 := by
    intro e
    rw [e,zero_mul] at u
    exact zero_ne_one u
  exact mul_left_cancel₀ hn (u.trans v.symm)

theorem auxiliary_p (w p l : ℕ) [CharP F p] : (auxDeg w p l : F) = 1 := by
  simp [auxDeg]

theorem auxiliary_l (w p l : ℕ) [CharP F l] : (auxDeg w p l : F) = 1 := by
  simp [auxDeg]

theorem weight_action (a y : F) (m w : ℕ) :
    (a ^ w * y) ^ m = (a ^ m) ^ w * y ^ m := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm w m]

theorem auxiliary_action (a x y : F) (m w : ℕ) :
    (a ^ m) ^ w * x + (a ^ w * y) ^ m = a ^ (m*w) * (x + y ^ m) := by
  rw [weight_action, ← mul_add, pow_mul]

theorem fixed_cover_character {a x y : F} {m w : ℕ} (ha : a ^ m = 1) :
    (a ^ m) ^ w * x + (a ^ w * y) ^ m = x + y ^ m := by
  rw [weight_action,ha,one_pow,one_mul,one_mul]

theorem nontrivial_after_weight {a : F} {w p l : ℕ}
    (h : a ^ auxDeg w p l = 1) (hne : a ≠ 1) : a ^ w ≠ 1 := by
  intro he
  exact hne (weight_faithful h (one_pow _) (he.trans (one_pow w).symm))

end QV.Homogeneous
