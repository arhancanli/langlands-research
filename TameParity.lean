import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace QV.Tame

/-!
A unipotent of order two in the three frames acts through the
sign at each place. Stabilizers then impose a parity constraint
on every global section of the upper root line.
-/

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def phase (v : V) (b : Bool) : V := if b then -v else v

theorem sign_of_zero_average (v u : V) (h : v + u = 0) : u = -v := by
  rw [← add_right_inj v, add_neg_cancel, h]

include k in
theorem odd_stabilizer (v : V) (a b c : Bool)
    (hs : phase (phase (phase v a) b) c = v)
    (ho : ((a ^^ b) ^^ c) = true) : v = 0 := by
  have hv : -v = v := by
    cases a <;> cases b <;> cases c <;> simp_all [phase]
  have hz : (2 : k) • v = 0 := by
    rw [two_smul]
    calc
      v + v = -v + v := by rw [hv]
      _ = 0 := neg_add_cancel v
  have h := congrArg (fun w : V => (2 : k)⁻¹ • w) hz
  simpa only [← mul_smul, inv_mul_cancel₀ (show (2 : k) ≠ 0 by norm_num), one_smul, smul_zero] using h

-- Values in the order 0, 1, infinity for a homogeneous form.
-- In positive even degree, the first monomial is supported
-- on 0 and 1. Adding a mixed monomial leaves the single value at 0.
def evenWitness (n : ℕ) : Bool × Bool × Bool :=
  if n = 0 then (true,true,true) else (true,false,false)

include k in
theorem even_vanishes (v : V) (n : ℕ)
    (hs : let x := evenWitness n
          phase (phase (phase v x.1) x.2.1) x.2.2 = v) : v = 0 := by
  apply odd_stabilizer (k := k) v _ _ _ hs
  unfold evenWitness
  split <;> decide

theorem odd_linear_survives (v : V) (a b : Bool) :
    phase (phase (phase v a) (a ^^ b)) b = v := by
  cases a <;> cases b <;> simp [phase]

theorem sign_unique (a b : Bool) :
    (∀ c : Bool, ((a ^^ b) ^^ c) = false → c = (a ^^ b)) := by
  intro c
  cases a <;> cases b <;> cases c <;> decide

-- Group character of the geometric inertia of order three.
theorem reverse_three {G : Type*} [Group G] (r s : G)
    (h : s * r * s⁻¹ = r⁻¹) (hr : r ^ 3 = 1) :
    s * r * s⁻¹ = r ^ 2 := by
  rw [h]
  apply inv_eq_of_mul_eq_one_right
  simpa [pow_succ', pow_succ] using hr

end QV.Tame
