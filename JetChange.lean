import JetBasis
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Jet

/-! The binary quadratic form c x² + b y² on the flag line.
The obstruction multiplies by the squared determinant. Variable
changes of frame introduce no derivatives of the frame entries. -/
variable {K : Type*} [Field K] [CharP K 2]

def coeff (c b r s : K) : K := c*r^2 + b*s^2

theorem frame_derivative (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (c b r s : K) :
    D (coeff c b r s) = coeff (D c) (D b) r s := by
  unfold coeff
  rw [add,prod,prod,square_derivative D prod,square_derivative D prod]
  simp

theorem derivative_change (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (c b r s m n : K) :
    coeff c b m n * D (coeff c b r s) - coeff c b r s * D (coeff c b m n) =
      (r*n-s*m)^2 * (b*D c-c*D b) := by
  rw [frame_derivative D add prod,frame_derivative D add prod]
  have z : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  unfold coeff
  have m2 : (r*n-s*m)^2 = r^2*n^2-s^2*m^2 := by
    linear_combination (s^2*m^2-r*n*s*m)*z
  rw [m2]
  ring

omit [CharP K 2] in
theorem derivative_scale (D : K → K) (prod : ∀ b c, D (b*c) = D b*c+b*D c)
    (c b e : K) : (e*b)*D (e*c) - (e*c)*D (e*b) = e^2*(b*D c-c*D b) := by
  rw [prod,prod]
  ring

theorem jet_invariant (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (c b r s m n : K)
    (h : r*n - s*m ≠ 0) :
    coeff c b m n * D (coeff c b r s) = coeff c b r s * D (coeff c b m n) ↔
    b*D c = c*D b := by
  rw [← sub_eq_zero, derivative_change D add prod, mul_eq_zero,
      or_iff_right (pow_ne_zero _ h), sub_eq_zero]

end QV.Jet
