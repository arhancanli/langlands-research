import CutPoles
import Mathlib.Tactic.Ring

/-! Clearing the absolute trace by a common denominator. The highest
power gives a nonzero value at the chosen pole, even for non-prime fields. -/
noncomputable section
namespace QV.Cut
open Finset Polynomial
variable {K : Type*} [Field K] {M r p d : ℕ}

def traceValue (p d : ℕ) (x : K) := ∑ i ∈ range (d+1), x^(p^i)

def traceNumerator (p d : ℕ) (P Q : K[X]) (y c : K) : K[X] :=
  (∑ i ∈ range (d+1), (C y*P)^(p^i)*Q^(p^d-p^i)) - C c * Q^(p^d)

theorem trace_degree (hp : 1 < p) (d : ℕ) {N : ℕ} {P Q : K[X]}
    (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) (y c : K) :
    (traceNumerator p d P Q y c).natDegree ≤ p^d*N := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_sum_le_of_forall_le _ _ ?_) ((natDegree_C_mul_le _ _).trans ?_)
  · intro i hi
    have hle := Nat.pow_le_pow_right (show 0 < p by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans hP))
      (Nat.mul_le_mul_left _ hQ)).trans ?_
    rw [← add_mul, Nat.add_sub_of_le hle]
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ hQ

theorem trace_at_pole (hp : 1 < p) (d : ℕ) {P Q : K[X]} {u : K}
    (hP : P.eval u ≠ 0) (hQ : Q.eval u = 0) {y : K} (hy : y ≠ 0) (c : K) :
    (traceNumerator p d P Q y c).eval u ≠ 0 := by
  have hpd : p^d ≠ 0 := (Nat.pow_pos (show 0 < p by omega)).ne'
  simp only [traceNumerator,eval_sub,eval_finsetSum,eval_mul,eval_pow,eval_C,hQ,
    zero_pow hpd,mul_zero,sub_zero]
  rw [sum_range_succ,sum_eq_zero,zero_add,Nat.sub_self,pow_zero,mul_one]
  · exact pow_ne_zero _ (mul_ne_zero hy hP)
  · intro i hi
    have h := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp (mem_range.mp hi))
    rw [zero_pow h.ne',mul_zero]

theorem trace_clear (hp : 1 < p) (d : ℕ) (P Q : K[X]) (y c u v : K)
    (he : P.eval u=v*Q.eval u) :
    (traceNumerator p d P Q y c).eval u =
      (traceValue p d (y*v)-c) * (Q.eval u)^(p^d) := by
  simp only [traceNumerator,eval_sub,eval_finsetSum,eval_mul,eval_pow,eval_C,he,
    traceValue,sub_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.pow_le_pow_right (show 0 < p by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))
  rw [← mul_assoc,mul_pow, mul_assoc, ← pow_add,Nat.add_sub_of_le hle]

theorem detect_trace (hp : 1 < p) (d : ℕ)
    {a : Fin M → K} (ha : Function.Injective a) (i : Fin M) (hr : 0 < r)
    {P : Fin M → K[X]} (hP : ∀ i, (P i).natDegree < r) (he : (P i).eval (a i) ≠ 0)
    {ι : Type*} [Fintype ι] {x : ι → K} (hx : Function.Injective x)
    (hu : ∀ l j, x l ≠ a j) (hc : p^d*(r*M) < Fintype.card ι)
    {y : K} (hy : y ≠ 0) (c : K) :
    ∃ l, traceValue p d (y * fractions a r P (x l)) ≠ c := by
  by_contra! h
  apply trace_at_pole hp d (pole_num ha i hr he) (pole_den a i hr) hy c
  have hz : traceNumerator p d (numerator a r P) (denominator a r) y c=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro l
      rw [trace_clear hp d _ _ y c _ _ (clear_poles a P r (x l) (hu l)),h,sub_self,zero_mul]
    · have hm : 0 < M := by have := i.isLt; omega
      have hd := trace_degree hp d (degree_num a hP hm hr).le (degree_den (r:=r) a).le y c
      exact hd.trans_lt hc
  rw [hz,eval_zero]

end QV.Cut
