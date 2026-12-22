import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace QV.Tower3

/-! A lift of an involution can be chosen to have two-power order.
In the application the quotient retains all cyclotomic data, while
the kernel remembers the residual matrices. -/

variable {G H : Type*} [Group G] [Group H]

theorem involution_lift [Finite G] (π : G →* H) (sur : Function.Surjective π)
    (c : H) (hc : c^2 = 1) : ∃ x : G, π x = c ∧ ∃ a : ℕ, x^(2^a) = 1 := by
  obtain ⟨z, hz⟩ := sur c
  obtain ⟨k,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos z).ne'
  refine ⟨z^m,?_,k,?_⟩
  · obtain ⟨i,rfl⟩ := hm
    rw [map_pow,hz,pow_add,pow_mul,hc,one_pow,pow_one,one_mul]
  · rw [← pow_mul, Nat.mul_comm, ← h, pow_orderOf_eq_one]

theorem conjugate_square (x g : G) :
    (x*g)^2 = (x*g*x⁻¹)*x^2*g := by
  rw [sq,sq,mul_assoc (x*g) x⁻¹, inv_mul_cancel_left]
  simp only [mul_assoc]

theorem scalar_power (x a b : G) (n : ℕ) (hx : x^n = 1)
    (ha : Commute a x) (hb : Commute b x) (hab : Commute a b) :
    (a*x*b)^n = (b*x*a)^n ∧ (a*x*b)^n = (a*b)^n := by
  have left : (a*x*b)^n = (a*b)^n := by
    rw [mul_assoc a x, hb.symm.eq, ← mul_assoc,
      (ha.mul_left hb).mul_pow, hx, mul_one]
  refine ⟨?_,left⟩
  rw [left, mul_assoc b x, ha.symm.eq, ← mul_assoc,
      (hb.mul_left ha).mul_pow, hx, mul_one,hab.eq]

theorem twist_descent {A : Type*} [CommGroup A] (d dc u uc : A)
    (det : dc = d*u^3) (inv : u*uc = 1) :
    dc * uc = (d*u)*u := by
  rw [det, mul_assoc d, pow_succ u 2, mul_assoc (u^2), inv,
      mul_one,sq,mul_assoc]

end QV.Tower3
