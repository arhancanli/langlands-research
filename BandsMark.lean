import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

noncomputable section
namespace QV.Bands

/-! The determinant correction on a cyclic induction and the ramified
character used to distinguish its summands. -/

variable {G : Type*} [CommGroup G]

theorem product_cancel {I : Type*} [Fintype I] (e : Equiv.Perm I)
    (d : I → G) : (∏ i, d i / d (e i)) = 1 := by
  rw [Finset.prod_div_distrib, Equiv.prod_comp, div_self']

theorem sign_cancel (a x : G) (h : a^2 = 1) :
    a * (a * x) = x := by rw [← mul_assoc, ← sq, h, one_mul]

theorem half_exponent (n : ℕ) (even : Even n) : 2*(n*(n-1)/2) = n*(n-1) := by
  obtain ⟨r, e⟩ := even
  have h : n*(n-1) = r*(n-1)+r*(n-1) := by
    conv => lhs; arg 1; rw [e]
    rw [add_mul]
  omega

theorem determinant (a c z : G) (k d : ℕ)
    (hc : c^2 = z^(k*d-1)) (ha : a^d = 1) (even : Even d) :
    a^d * (c^d)^k = z^((k*d)*(k*d-1)/2) := by
  rw [ha, one_mul, ← pow_mul, Nat.mul_comm d k]
  have he : Even (k*d) := even.mul_left k
  obtain ⟨i, hi⟩ := he
  have eq : k*d = 2*i := by omega
  have h : (k*d)*(k*d-1)/2 = (k*d-1)*i := by
    have h' : (k*d)*(k*d-1) = (k*d-1)*i+(k*d-1)*i := by
      calc
        _ = (k*d-1)*(k*d) := Nat.mul_comm _ _
        _ = (k*d-1)*(i+i) := congrArg (fun x => (k*d-1)*x) hi
        _ = _ := Nat.mul_add _ _ _
    omega
  rw [h]
  exact (congrArg (fun t => c^t) eq).trans (by rw [pow_mul, hc, ← pow_mul])

-- A value which occurs just once in the cyclic list fixes the translation.
omit [CommGroup G] in
theorem distinct_shift {I : Type*} [Group I] (u : I → G)
    (h : ∀ i, u i = u 1 → i = 1) (s t : I)
    (he : ∀ i, u (s*i) = u (t*i)) : s = t := by
  have e := he t⁻¹
  rw [mul_inv_cancel] at e
  exact mul_inv_eq_one.mp (h _ e)

end QV.Bands
