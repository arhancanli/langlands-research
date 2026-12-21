import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Ring

/-!
The two finite difference extractions at (15). S can be the kernel of
any additive character, so no linearity over the valuation ring is assumed.
-/
namespace QV.Nearby
open Finset Nat fwdDiff

variable {R : Type*} [CommRing R]

def response (c : ℕ → R) (r : ℕ) (x : R) := ∑ i ∈ range (r+1), c i * x^i

theorem response_sum (c : ℕ → R) (r : ℕ) :
    response c r = ∑ i ∈ range (r+1), c i • (fun x : R => x^i) := by
  ext x
  simp [response]

theorem diff_mem (S : AddSubgroup R) {f : R → R} (r : ℕ) (y : R)
    (h : ∀ i : ℕ, i ≤ r → f (y + i) ∈ S) :
    (Δ_[1]^[r] f) y ∈ S := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine S.sum_mem fun i hi => S.zsmul_mem ?_ _
  rw [nsmul_one]
  exact h i (Nat.lt_succ_iff.mp (mem_range.mp hi))

theorem response_top (c : ℕ → R) (r : ℕ) (y : R) :
    (Δ_[1]^[r] (response c r)) y = (r.factorial : R) * c r := by
  rw [response_sum,fwdDiff_iter_finsetSum,sum_range_succ,sum_eq_zero,zero_add]
  · rw [fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial]
    simp [mul_comm]
  · intro j hj
    rw [fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hj),smul_zero]

theorem diff_power (a : R) (s : ℕ) :
    (Δ_[a] fun x : R => x^s) =
      ∑ i ∈ range s, (a^(s-i) * (s.choose i : R)) • (fun x : R => x^i) := by
  ext x
  simp only [fwdDiff,add_pow,sum_range_succ,sum_apply,Pi.smul_apply,
             smul_eq_mul, Nat.sub_self,pow_zero,choose_self,cast_one,mul_one,
             add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by ring

theorem mixed_low (a : R) {s r : ℕ} (hs : s ≤ r) :
    (Δ_[1]^[r] (Δ_[a] fun x : R => x^s)) = 0 := by
  rw [diff_power,fwdDiff_iter_finsetSum]
  refine sum_eq_zero fun i hi => ?_
  rw [fwdDiff_iter_const_smul,
      fwdDiff_iter_pow_eq_zero_of_lt (lt_of_lt_of_le (mem_range.mp hi) hs),smul_zero]

theorem mixed_top (a : R) (r : ℕ) (y : R) :
    (Δ_[1]^[r] (Δ_[a] fun x : R => x^(r+1))) y =
      ((r+1).factorial : R) * a := by
  rw [diff_power,fwdDiff_iter_finsetSum,sum_range_succ,sum_eq_zero,zero_add]
  · rw [fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial]
    simp [Nat.factorial_succ,choose_succ_self_right]
    ring
  · intro i hi
    rw [fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi),smul_zero]

theorem shifted_top (c : ℕ → R) (a : R) (r : ℕ) (y : R) :
    (Δ_[1]^[r] (Δ_[a] (response c (r+1)))) y =
      ((r+1).factorial : R) * a * c (r+1) := by
  rw [response_sum, fwdDiff_finsetSum,fwdDiff_iter_finsetSum,
      sum_range_succ,sum_eq_zero,zero_add]
  · rw [fwdDiff_const_smul,fwdDiff_iter_const_smul,Pi.smul_apply,mixed_top,smul_eq_mul,mul_comm]
  · intro i hi
    rw [fwdDiff_const_smul,fwdDiff_iter_const_smul,
        mixed_low a (Nat.lt_succ_iff.mp (mem_range.mp hi)),smul_zero]

theorem extract_shift (S : AddSubgroup R) (c : ℕ → R) (a : R) (r : ℕ)
    (h : ∀ i : ℕ, i ≤ r →
      response c (r+1) (1+i+a) - response c (r+1) (1+i) ∈ S) :
    ((r+1).factorial : R) * a * c (r+1) ∈ S := by
  rw [← shifted_top c a r 1]
  exact diff_mem S r 1 h

theorem extract_scale (S : AddSubgroup R) (c : ℕ → R) (a : R) (r : ℕ)
    (h : ∀ i : ℕ, i ≤ r →
      response c (r+1) (a*(1+i+1)) - response c (r+1) (a*(1+i)) ∈ S) :
    ((r+1).factorial : R) * a^(r+1) * c (r+1) ∈ S := by
  let d : ℕ → R := fun j => c j * a^j
  have hd : ∀ x, response d (r+1) x = response c (r+1) (a*x) := by
    intro x
    simp [response,d,mul_pow,mul_assoc]
  have hh : ((r+1).factorial : R) * 1 * d (r+1) ∈ S :=
    extract_shift S d 1 r (fun i hi => by rw [hd,hd]; exact h i hi)
  simpa only [d, mul_one,mul_assoc, mul_comm (c (r+1))] using hh

end QV.Nearby
