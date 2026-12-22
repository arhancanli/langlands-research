import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.Sieve

/-! Integer tests for the swaps of local weights and the separated
sequence of auxiliary systems. -/
open Function

theorem separated_add {a b i j n : ℤ}
    (his : 0 ≤ i) (hit : i < n) (hjs : 0 ≤ j) (hjt : j < n)
    (sep : a = b ∨ a+n ≤ b ∨ b+n ≤ a)
    (eq : a+i = b+j) : a = b ∧ i = j := by omega

theorem adjacent_collision {a b n : ℤ} (h : a < b) (hh : b < a + n) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n ∧ a+i=b+j ∧ i ≠ j :=
  ⟨b-a,0, by omega⟩

theorem close_comparison {n a b : ℤ}
    (h : a < b) (hc : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n →
     a+i = b+j → i=j) : a+n ≤ b := by
  by_contra! h'
  obtain ⟨i,j,hi,hi',hj,hj',he,hne⟩ := adjacent_collision h h'
  exact hne (hc _ _ hi hi' hj hj' he)

theorem sums_injective {I J : Type*} (x : I → ℤ) (y : J → ℤ) (n : ℤ)
    (hx : Injective x) (hy : Injective y)
    (sep : ∀ i j, x i = x j ∨ x i + n ≤ x j ∨ x j + n ≤ x i)
    (span : ∀ i j, y i - y j < n) :
    Injective (fun z : I × J => x z.1 + y z.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  change x i + y a = x j + y b at he
  have s := sep i j
  have h := span a b
  have h' := span b a
  exact Prod.ext (hx (show x i = x j by omega)) (hy (show y a = y b by omega))

theorem four_spaced (a b : ℤ) (ha : 2 ≤ a) (hb : a+4 ≤ b)
    {x y : ℤ} (hx : x = -b ∨ x = -a ∨ x = a ∨ x = b)
    (hy : y = -b ∨ y = -a ∨ y = a ∨ y = b) (hxy : x ≠ y) :
    x+4 ≤ y ∨ y+4 ≤ x := by omega

theorem different_width {a b c d t : ℤ} (h : b-a < d-c) :
    ¬ (c = a+t ∧ d = b+t) ∧ ¬ (c = -b+t ∧ d = -a+t) := by omega

theorem next_dilation {r m a b : ℤ}
    (hm : m < r) (hp : 0 ≤ m) (ha : a < b) : r*a+m < r*b := by
  have h := mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) (show 0 ≤ r by omega)
  rw [mul_add, mul_one] at h
  omega

theorem marker_invariant {G : Type*} [Group G] (x : G) (m k : ℕ)
    (hx : x^m = 1) : x^(1+k*m) = x := by
  rw [pow_add, pow_one, Nat.mul_comm, pow_mul, hx, one_pow, mul_one]

end QV.Sieve
