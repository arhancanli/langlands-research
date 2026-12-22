import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

noncomputable section
namespace QV.Sieve

/-! Arithmetic used to choose the field of coefficients for a residual twist. -/
open Finset

def series (q : ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, q^i

theorem telescope (q : ℤ) (k : ℕ) : (q-1) * series q k = q^k - 1 := by
  unfold series
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem congruent_one (q n : ℤ) (h : n ∣ q-1) (i : ℕ) : n ∣ q^i-1 := by
  rw [← telescope]
  exact dvd_mul_of_dvd_left h _

theorem enough_roots (p : ℤ) (n : ℕ) (h : (n : ℤ) ∣ p+1) :
    n * (p^2 - 1) ∣ p^(2*n)-1 := by
  have hd : (n : ℤ) ∣ p^2-1 := by
    rw [show p^2-1 = (p+1)*(p-1) by ring]
    exact dvd_mul_of_dvd_left h _
  have hs : (n : ℤ) ∣ series (p^2) n - n := by
    have hz : (∑ _i ∈ range n, (1 : ℤ)) = n := by simp
    convert dvd_sum (s := range n) (f := fun i => (p^2)^i-1)
      (fun i _ => congruent_one _ _ hd i) using 1
    rw [sum_sub_distrib, hz]
    rfl
  have he : (n : ℤ) ∣ series (p^2) n := by
    simpa using dvd_add hs (dvd_refl (n : ℤ))
  rw [pow_mul, ← telescope (p^2) n, mul_comm ((p : ℤ)^2-1)]
  exact mul_dvd_mul he (dvd_refl _)

theorem lift_determinant {G : Type*} [CommGroup G] (b det target : G) (n : ℕ)
    (h : b^n = target / det) : det * b^n = target := by
  rw [h, mul_comm, div_mul_cancel]

theorem no_minus_one (p a b : ℕ) (ha : 1 < a) (hp : p % a = 1)
    (hm : b % a ≠ 1) (j : ℕ) : (p^j) % a ≠ b % a := by
  rw [Nat.pow_mod, hp, one_pow, Nat.mod_eq_of_lt ha]
  exact Ne.symm hm

theorem norm_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (res : A → B) (cor : B → A) (n : ℕ)
    (reaches : Function.Surjective res)
    (degree : ∀ a, cor (res a) = n • a) (torsion : ∀ a, n • a = (0 : A))
    (b : B) : cor b = 0 := by
  obtain ⟨a,rfl⟩ := reaches b
  exact (degree a).trans (torsion a)

theorem kills_obstruction {A B C D T : Type*}
    [Zero A] [Zero C] [Zero D] [Zero T]
    (res : A → C) (cor : D → B)
    (l : A → B → T) (r : C → D → T)
    (h : ∀ x y, r (res x) y = l x (cor y))
    (perfect : ∀ z, (∀ y, r z y = 0) → z = 0)
    (z : B) (hz : ∀ x, l x z = 0) (hc : ∀ y, cor y = z)
    (x : A) : res x = 0 := by
  exact perfect _ fun y => by rw [h, hc, hz]

end QV.Sieve
