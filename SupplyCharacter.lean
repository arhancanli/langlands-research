import SupplySphere

/-! Values of the tree polynomial on parameters and its arithmetic mean. -/
noncomputable section
open Polynomial
namespace QV.Supply
variable {K : Type*} [Field K] {q : ℕ} {b c : K}

theorem telescopes (h : b*c = (q:K)) (n : ℕ) :
    (U K q (n+1)).eval (b+c) - c*(U K q n).eval (b+c) = b^(n+1) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U,eval_sub,eval_mul,eval_X,eval_mul,eval_C,← h,pow_succ,← ih]
    ring

theorem twin_parameter (h : b*c = (q:K)) (n : ℕ) :
    (twin K q n).eval (b+c) = b^(n+2)+c^(n+2) := by
  have hb := telescopes h n
  have hc := telescopes ((mul_comm c b).trans h) n
  rw [add_comm c b] at hc
  rw [twin,U,eval_sub,eval_sub,eval_mul,eval_X,eval_mul,eval_C,← h,
    pow_succ b (n+1),pow_succ c (n+1),← hb,← hc]
  ring

theorem twin_unit {a z : K} (ha : a^2 = (q:K)) (hz : z ≠ 0) (n : ℕ) :
    (twin K q (2*n)).eval (a*(z+z⁻¹)) =
      (q:K)^(n+1) * (z^(2*n+2)+(z⁻¹)^(2*n+2)) := by
  have h : (a*z)*(a*z⁻¹)=(q:K) := by
    rw [← ha,pow_two,mul_mul_mul_comm,mul_inv_cancel₀ hz,mul_one]
  rw [mul_add,twin_parameter h,mul_pow,mul_pow,← ha,← pow_mul, Nat.mul_succ]
  ring

theorem root_of_unity {a z : K} (ha : a^2 = (q:K)) (hz : z^120 = 1) :
    (twin K q (2*59)).eval (a*(z+z⁻¹)) = 2*(q:K)^60 := by
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 120 ≠ 0)] at hz
    exact zero_ne_one hz
  rw [twin_unit ha h,inv_pow,show 2*59+2=120 by decide,hz,inv_one,
    one_add_one_eq_two,mul_comm]

end QV.Supply
