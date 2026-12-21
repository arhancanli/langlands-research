import ArthurWindow

noncomputable section
namespace QV.Arthur
open Finset
open scoped ComplexConjugate
variable {ι κ : Type*} {E : Finset ι} {B : Finset κ} {z : ι → ℂ} {y : κ → ℂ}
  {δ : ℝ} {M n : ℕ}

def signal (E : Finset ι) (z : ι → ℂ) (n : ℕ) := wave E z (fun _ => 1) n

def diff (B : Finset κ) (y : κ → ℂ) (x : ℂ) := ∏ j ∈ B, (x - y j)

theorem filtered {D : Finset κ} (hy : ∀ j ∈ D, ‖y j‖ = 1)
    (h : ∀ k, n ≤ k → k ≤ n + D.card →
      ‖signal E z k - signal B y k‖ ≤ δ) :
    ‖wave E z (fun i => diff D y (z i)) n -
      wave B y (fun j => diff D y (y j)) n‖ ≤ 2^D.card * δ := by
  classical
  induction D using Finset.induction_on generalizing n with
  | empty => simpa [signal,diff] using h n le_rfl (by simp)
  | @insert j D hj ih =>
    have hy' : ∀ j ∈ D, ‖y j‖=1 := fun i hi => hy i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem hj] at h ⊢
    have a := ih (n:=n+1) hy' (fun k hk hk' => h k (by omega) (by omega))
    have b := ih (n:=n) hy' (fun k hk hk' => h k hk (by omega))
    have f (x : ℂ) : diff (insert j D) y x = (x - y j) * diff D y x := by
      rw [diff, diff, prod_insert hj]
    simp only [f]
    rw [slide, slide, sub_sub_sub_comm, ← mul_sub, pow_succ', mul_assoc]
    exact doubleBound (hy j (mem_insert_self _ _)) a b

theorem vanish : wave B y (fun j => diff B y (y j)) n = 0 := by
  unfold wave
  apply sum_eq_zero
  intro j hj
  have hd : diff B y (y j) = 0 := prod_eq_zero hj (sub_self _)
  simp only [hd, zero_mul]

theorem downshift {x : ℂ} (hx : ‖x‖=1) (a : ℕ) : (conj x)^a * x^a = 1 := by
  rw [← mul_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
  simp

def rev (B : Finset κ) (y : κ → ℂ) (x : ℂ) := ∏ j ∈ B, (1 - conj (y j) * x)

theorem rev_eq (x : ℂ) (hx : ‖x‖=1) :
    rev B y x * (conj x)^B.card = conj (diff B y x) := by
  unfold rev diff
  rw [← Finset.prod_const, ← prod_mul_distrib, map_prod]
  apply prod_congr rfl
  intro j _
  have hu : x * conj x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
    simp
  rw [map_sub, sub_mul, mul_assoc, hu, mul_one, one_mul]

theorem terminal {c : ι → ℂ} (hy : ∀ j ∈ B, ‖y j‖ = 1)
    (h : ∀ k, n ≤ k → k ≤ n + B.card → ‖wave E z c k‖ ≤ δ) :
    ‖wave E z (fun i => rev B y (z i) * c i) n‖ ≤ 2^B.card * δ := by
  classical
  induction B using Finset.induction_on generalizing n with
  | empty => simpa [rev] using h n le_rfl (by simp)
  | @insert j B hj ih =>
    have hy' : ∀ j ∈ B, ‖y j‖=1 := fun i hi => hy i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem hj] at h ⊢
    have a := ih (n:=n+1) hy' (fun k hk hk' => h k (by omega) (by omega))
    have b := ih (n:=n) hy' (fun k hk hk' => h k hk (by omega))
    have eq : wave E z (fun i => rev (insert j B) y (z i) * c i) n =
        wave E z (fun i => rev B y (z i)*c i) n -
          conj (y j) * wave E z (fun i => rev B y (z i)*c i) (n+1) := by
      unfold wave rev
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [prod_insert hj]
      ring
    rw [eq, pow_succ', mul_assoc]
    exact doubleBound ((Complex.norm_conj _).trans (hy j (mem_insert_self _ _))) b a

end QV.Arthur
