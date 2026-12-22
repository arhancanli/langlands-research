import WedgeMove

noncomputable section
namespace QV.Exterior

/-! Canonical coordinates of alternating matrices. No division
by two is required, even for off-diagonal coefficients. -/

open Matrix
variable {I K : Type*} [LinearOrder I] [Fintype I] [Field K]

def upperEntry (B : Matrix I I K) (x y : I) : K := if x < y then B x y else 0

omit [Fintype I] in
theorem from_upper {B : Matrix I I K} (a : alternating B) (x y : I) :
    upperEntry B x y - upperEntry B y x = B x y := by
  unfold upperEntry
  rcases lt_trichotomy x y with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · subst y; simp [a.1]
  · simp [h,not_lt_of_ge h.le,a.2 x y]

theorem sum_entry (w : I → I → K) (x y : I) :
    (∑ i, ∑ j, w i j • blade i j : Matrix I I K) x y = w x y - w y x := by
  simp [Matrix.sum_apply, Matrix.smul_apply, blade_entry, smul_eq_mul,
    mul_sub, mul_ite, ite_and, Finset.sum_sub_distrib]

theorem from_blades {B : Matrix I I K} (a : alternating B) :
    (∑ i, ∑ j, upperEntry B i j • blade i j : Matrix I I K) = B := by
  ext x y
  exact (sum_entry (upperEntry B) x y).trans (from_upper a x y)

theorem span_all {S : Submodule K (Matrix I I K)} (f : ∀ i j, blade i j ∈ S)
    {B : Matrix I I K} (a : alternating B) : B ∈ S := by
  rw [← from_blades a]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (f i j)

end QV.Exterior
