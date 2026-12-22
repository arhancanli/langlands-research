import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Short

/- Four jets suffice for the missing invariant of degree six. -/
variable {R : Type*} [CommRing R]

theorem sixth_factor [CharP R 3] (c z : R) :
    (c+z)^6-c^6 = z^3 * (2*c^3 + z^3) := by
  have e : (c+z)^3 = c^3+z^3 := add_pow_char c z 3
  calc
    _ = ((c+z)^3)^2-c^6 := by ring
    _ = _ := by rw [e]; ring

theorem no_fourth {z s : R} (hz : z^4 = 0) (hs : z^2 ∣ s) :
    s^2 = 0 := by
  obtain ⟨b,rfl⟩ := hs
  rw [mul_pow, ← pow_mul]
  change z^4 * b^2 = _
  rw [hz, zero_mul]

theorem third_exact {z : R} (c : Rˣ) [CharP R 3]
    (hunit : IsUnit (2:R)) (hz : z^4=0) (hn : z^3 ≠ 0) :
    ((c:R)+z)^6-(c:R)^6 ≠ 0 := by
  have hu := hunit.mul (c.isUnit.pow 3)
  rw [sixth_factor,mul_add, ← pow_add]
  have h6 : z^(3+3)=0 := by
    change z^(4+2)=_
    rw [pow_add,hz,zero_mul]
  rw [h6,add_zero]
  intro h
  exact hn (hu.mul_left_eq_zero.mp h)

theorem linear_coefficient [CharP R 3] (c : Rˣ)
    (hunit : IsUnit (2:R)) {z s r a : R}
    (hz : z^4 = 0) (hn : z^3 ≠ 0) (hs : z^2 ∣ s)
    (he : ((c:R)+z)^6-(c:R)^6 = a*s + s^2*r) :
    a ≠ 0 ∧ s ≠ 0 := by
  have h := third_exact c hunit hz hn
  rw [he,no_fourth hz hs,zero_mul,add_zero] at h
  exact ⟨fun e => h (by rw [e,zero_mul]), fun e => h (by rw [e,mul_zero])⟩

theorem slice_uniqueness {s t a b : R}
    (h : IsUnit (a+(s+t)*b)) (e : a*s+s^2*b = a*t+t^2*b) :
    s = t := by
  have h0 : (s-t)*(a+(s+t)*b)=0 := by
    calc
      _ = (a*s+s^2*b)-(a*t+t^2*b) := by ring
      _ = 0 := by rw [e,sub_self]
  exact sub_eq_zero.mp (h.mul_left_eq_zero.mp h0)

theorem cubic_rescaling {z : R} (h : z ≠ 0) [IsDomain R] (s t : R) :
    z^2 * (z*s+z^4*t) = z^3*s+z^6*t ∧
      ∀ y, z^2*y=z^3*s+z^6*t → y=z*s+z^4*t := by
  have eq : z^2*(z*s+z^4*t)=z^3*s+z^6*t := by ring
  exact ⟨eq,fun _ e => mul_left_cancel₀ (pow_ne_zero _ h) (e.trans eq.symm)⟩

end QV.Short
