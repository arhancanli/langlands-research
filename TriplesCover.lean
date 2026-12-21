import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The degree-four cover and the two scalar Frobenius tests. -/
namespace QV.Triples
variable {K : Type*} [Field K]

theorem genus_data (g : ℕ) (hg : 2 ≤ g) :
    let b := (2*g+6)/3
    let r := (2*g+6)%3
    3 ≤ b ∧ r < 3 ∧ b%2=r%2 ∧ 3*b+r=2*g+6 := by
  dsimp
  omega

theorem hermitian_count (p : ℕ) (hp : 2 ≤ p) :
    2*(p+1)+(p-2)*(p+1)^2+(p+1)=p^3+1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  ring

theorem fermat_to_curve (w z i : K) (hi : i^2= -1) (h : w^8+z^8=1) :
    (i*w*z^4)^2=(w^2)^5-w^2 := by
  rw [mul_pow,mul_pow,hi]
  linear_combination -w^2*h

theorem square_a (x y i : K) (hi : i^2= -1) : (-(-x),i*(i*y))=(x,-y) := by
  rw [neg_neg,← mul_assoc,← pow_two,hi,neg_one_mul]

theorem cover_b (x y i : K) (hi : i^2= -1) (hx : x ≠ 0) (h : y^2=x^5-x) :
    (i*y/x^3)^2=(1/x)^5-1/x := by
  rw [div_pow,mul_pow,hi,h]
  field_simp
  ring

theorem square_b (x y i : K) (hi : i^2= -1) (hx : x ≠ 0) :
    i*(i*y/x^3)/(1/x)^3= -y := by
  field_simp
  linear_combination y*hi

theorem cross_sign (x y i : K) :
    i*(i*y/x^3) = -(i*(i*y)/(-x)^3) := by
  rw [show (-x)^3= -(x^3) by ring, mul_div_assoc',div_neg,neg_neg]

theorem scalar_fourth (p d z : K) (hd : d^2=p^2) (hz : z^2= -d) :
    z^4=p^2 := by
  rw [show 4=2*2 by decide,pow_mul,hz,neg_sq,hd]

theorem quartic_discriminant (t : K) :
    256*((180*t+108)*t*(t-1))^3-27*(144*t*(t-1))^4 =
      256*36^3*t^3*(t-1)^3*(t-3)^2*(125*t+3) := by ring

theorem nodal_substitution (u w : K) :
    (-6+u*w)^4+(3+w)*(2+w)*(144*(-6+u*w)+180*(3+w)+108)=
      w^2*(u^4*w^2+(-24*u^3+144*u+180)*w+216*u^2+720*u+684) := by ring

end QV.Triples
