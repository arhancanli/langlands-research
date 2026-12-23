import EveryOrder

noncomputable section
namespace QV.Every

variable {S : Type*} [CommRing S]

theorem common_sign (x : S) (hx : x^2=1) : (1-x)*(1+x)=0 := by
  linear_combination -hx

theorem shifted_blocks (x A B A' B' : S) (hx : x^2=1) :
    (A+B)*(A'+B')+(A+x*B)*(A'+x*B') =
    2*(A*A'+B*B')+(1+x)*(A*B'+B*A') := by
  linear_combination (B*B') * hx

/-- Endomorphisms for the sign and the untwisted four. -/
theorem sign_end (x A B A' B' : S) (hx : x^2=1) :
    (1-x)*((A+B)*(A'+B')+(A+x*B)*(A'+x*B')) =
    2*((1-x)*(A*A')+(1-x)*(B*B')) := by
  rw [shifted_blocks _ _ _ _ _ hx]
  linear_combination (A*B'+B*A') * common_sign x hx

/-- Z denotes the scaled exterior square of the four. T is the mixed pair. -/
theorem sign_exterior (x Z T : S) (hx : x^2=1) :
    (1-x)*((1+Z+T)+(1+x^2*Z+x*T))=2*((1-x)*(1+Z)) := by
  rw [hx]
  linear_combination T * common_sign x hx

theorem end_orders (D : S →+ ℚ) (x A B A' B' : S) (hx : x^2=1)
    (ha : D ((1-x)*(A*A')) = 1)
    (hb : D ((1-x)*(B*B')) = 1)
    (hr : D ((1-x)*((A+B)*(A'+B'))) = 1)
    (hy : D ((1-x)*((A+x*B)*(A'+x*B'))) = 1) : False := by
  have h := congrArg D (sign_end x A B A' B' hx)
  rw [mul_add, map_add, hr, hy, two_mul, map_add, map_add, ha, hb] at h
  norm_num at h

theorem plane_orders (D : S →+ ℚ) (x Z T : S) (hx : x^2=1)
    (hr : D ((1-x)*(1+Z+T)) ≤ 1)
    (hy : D ((1-x)*(1+x^2*Z+x*T)) ≤ 1)
    (he : D (1-x) = 1) :
    D ((1-x)*Z) ≤ 0 := by
  have h := congrArg D (sign_exterior x Z T hx)
  rw [mul_add, map_add, two_mul, mul_add (1-x) 1 Z, mul_one, map_add, map_add, he] at h
  linarith

theorem fixed_planes (D : S →+ ℚ) (x T : S)
    (he : D (1-x) = 1) (ht : D ((1-x)*T) = 0) :
    D ((1-x)*(1+1+T)) = 2 := by
  rw [mul_add, mul_add, mul_one, map_add, map_add, ht, he]
  norm_num

theorem exchanged_planes (D : S →+ ℚ) (x U V T : S)
    (he : D (1-x) = 1) (hu : D ((1-x)*U) = 0)
    (hv : D ((1-x)*V) = 0) (ht : D ((1-x)*T) = 0) :
    D ((1-x)*(U+V+1+T)) = 1 := by
  rw [mul_add, mul_add, mul_add, mul_one, map_add, map_add, map_add, ht, hu, hv, he]
  norm_num

end QV.Every
