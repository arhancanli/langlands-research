import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Nat.GCD.Basic

noncomputable section
namespace QV.Mirror

/-! A uniform exponent reverses the finite parts of monodromy.
The tame remainder on each rational component goes to the last curve. -/

variable {G H : Type*} [Group G] [Group H]

theorem inverse_on_quotient (f : G →* H) (g : G) {d m : ℕ}
    (fits : m ∣ d + 1) (finite : (f g)^m = 1) :
    f (g^d) = (f g)⁻¹ := by
  obtain ⟨t,ht⟩ := fits
  rw [map_pow, ← mul_left_inj (f g), inv_mul_cancel, ← pow_succ, ht, pow_mul, finite, one_pow]

theorem correction_in_kernel (f : G →* H) (g : G) {d m : ℕ}
    (fits : m ∣ d + 1) (finite : (f g)^m = 1) :
    g^(d + 1) ∈ f.ker := by
  rw [MonoidHom.mem_ker, pow_succ, map_mul, inverse_on_quotient f g fits finite, inv_mul_cancel]

theorem rational_component (g : G) (d : ℕ) :
    (g⁻¹)^(d + 1) * g^(d+1) = 1 := by
  simp [inv_pow]

theorem kills_primary (g : G) {m p a b : ℕ}
    (le : a ≤ b) (period : g^(m * p^a) = 1) :
    (g^(p^b))^m = 1 := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← pow_mul, Nat.mul_comm _ m, pow_add, ← mul_assoc, pow_mul, period, one_pow]

theorem exponent_exists (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    ∃ d : ℕ, 1 < d ∧ m ∣ d + 1 ∧ p.Coprime d := by
  let t := 3 * (p*m)
  have h : 1 ≤ p*m := Nat.mul_pos hp hm
  have eq : t - 1 + 1 = t := by unfold t; omega
  refine ⟨t-1,by unfold t; omega,?_,?_⟩
  · rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left m p) 3
  have dv : p ∣ t - 1 + 1 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right p m) 3
  have q : p.gcd (t-1) ∣ t - 1 + 1 := (Nat.gcd_dvd_left _ _).trans dv
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp q)

end QV.Mirror
