import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Principal

/- The orbit test is triangular after effects invisible below a threshold
are ordered by their first visible coordinate. A power kills all later
effects of a direction, including over nonreduced coefficient rings. -/

variable {R : Type*} [CommRing R]

theorem kill_later {r m : ℕ} (h : r ≤ m) {t : R} (ht : t^r=0) (a : R) :
    a * t^m = 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,ht,zero_mul,mul_zero]

theorem first_component {r : ℕ} {t c y z : R}
    (hc : IsUnit c) (hy : y = c * t^r) (h : y+z=0)
    (hz : z=0) : t^r = 0 := by
  rw [hy,hz, add_zero] at h
  exact hc.mul_right_eq_zero.mp h

/-- Test of all blocks over an arbitrary ring. -/
theorem every_component {ι : Type*} (order power : ι → ℕ) (t : ι → R)
    (detect : ∀ j, (∀ k, order k < order j → t k ^ power k = 0) →
        ∃ c y z : R, IsUnit c ∧ y = c * t j ^ power j ∧ y+z=0 ∧ z=0)
    (i : ι) : t i ^ power i = 0 := by
  induction i using WellFounded.induction (measure order).wf with
  | h j ih =>
    obtain ⟨c,y,z,hc,hy,h,hz⟩ := detect j ih
    exact first_component hc hy h hz

variable {K : Type*} [Field K]

/-- A complementary space excludes all pure-power values at this block. -/
theorem block_exclusion {ι V : Type*} [Zero V] (P : ι → K) (e : ℕ)
    (q : (ι → K) → V) (z : V)
    (split : ∀ x, z = q x → x=0) (h : z = q (fun i => (P i)^e)) : P=0 := by
  have h0 := split _ h
  funext i
  exact eq_zero_of_pow_eq_zero (show (P i)^e = 0 from congrFun h0 i)

theorem global_induction {ι V : Type*} [Zero V] (j : ι → ℕ) (v : ι → V)
    (kill : ∀ i, (∀ k, j k < j i → v k = 0) → v i = 0) : v = 0 := by
  funext i
  change v i = 0
  induction i using WellFounded.induction (measure j).wf with
  | h a ih => exact kill a ih

end QV.Principal
