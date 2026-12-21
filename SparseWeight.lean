import SparseBrun
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots

/-! The arithmetic inputs to the simultaneous sieve. -/
noncomputable section
open Finset
namespace QV.Sparse

theorem forbidden_card {F : Type*} [Field F] {p q : Polynomial F} (hp : p ≠ 0)
    (hq : q ≠ 0) {n : ℕ} (hp' : p.natDegree ≤ n) (hq' : q.natDegree ≤ n)
    {Z : Finset F} (hZ : ∀ z ∈ Z, p.eval z = 0 ∨ q.eval z = 0) :
    Z.card ≤ 2*n := by
  have h : Z.val ⊆ (p*q).roots := by
    intro z hz
    rw [Polynomial.mem_roots (mul_ne_zero hp hq), Polynomial.IsRoot,
      Polynomial.eval_mul, mul_eq_zero]
    exact hZ z hz
  refine (Polynomial.card_le_degree_of_subset_roots h).trans
    (Polynomial.natDegree_mul_le.trans ?_)
  omega

theorem two_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    a^(k+1) + (k+1:ℝ)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    have h' : 0 ≤ (k+1:ℝ) * b^2 * a^k := by positivity
    rw [pow_succ (a+b) (k+1), Nat.cast_succ]
    rw [pow_succ a (k+1), pow_succ a k]
    rw [pow_succ a k] at h
    linarith

variable {ι : Type*} [DecidableEq ι]
def elem (s : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ j ∈ t, x j

theorem elem_insert (s : Finset ι) (x : ι → ℝ) (k : ℕ) {a : ι} (ha : a ∉ s) :
    elem (insert a s) x (k+1) = elem s x (k+1) + x a * elem s x k := by
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    apply disjoint_left.mpr
    intro u hu he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact ha ((mem_powersetCard.mp hu).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert a) (↑(s.powersetCard k) : Set (Finset ι)) := by
    intro u hu v hv he
    have hau : a ∉ u := fun h => ha ((mem_powersetCard.mp hu).1 h)
    have hav : a ∉ v := fun h => ha ((mem_powersetCard.mp hv).1 h)
    have ht := congrArg (fun t : Finset ι => t.erase a) he
    simpa [hau, hav] using ht
  unfold elem
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hi, mul_sum]
  congr 1
  refine sum_congr rfl fun u hu => prod_insert ?_
  exact fun h => ha ((mem_powersetCard.mp hu).1 h)

omit [DecidableEq ι] in
theorem elem_zero (s : Finset ι) (x : ι → ℝ) : elem s x 0 = 1 := by
  simp [elem]

theorem factorial_elem (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    k.factorial * elem s x k ≤ (∑ i ∈ s, x i)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elem_zero]
    | succ k =>
      have he : (∅ : Finset ι).powersetCard (k+1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [elem, he]
  | @insert a s ha ih =>
    cases k with
    | zero => simp [elem_zero]
    | succ k =>
      rw [elem_insert s x k ha, sum_insert ha, add_comm (x a)]
      have hsum := sum_nonneg (s := s) (fun i _ => hx i)
      refine le_trans ?_ (two_terms hsum (hx a) k)
      have h₂ := mul_le_mul_of_nonneg_left (ih k)
         (show 0 ≤ ((k:ℝ)+1)*x a from mul_nonneg (by positivity) (hx a))
      have h₁ := ih (k+1)
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₁ ⊢
      linarith

theorem weight_bound (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ)
    {A : ℝ} (h : ∑ i ∈ s, x i ≤ A) :
    elem s x k ≤ A^k / k.factorial := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (factorial_elem s x hx k).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => hx i) h _)

end QV.Sparse
