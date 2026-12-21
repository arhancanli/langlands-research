import ArthurEnergy

noncomputable section
namespace QV.Arthur
open Finset

variable {ι : Type*} {E : Finset ι} {z : ι → ℂ} {a p : ℕ → ℂ}
  {δ : ℝ} {M R r : ℕ}

def up (p : ℕ → ℂ) : ℕ → ℂ
| 0 => 0
| n+1 => p n

def step (r : ℕ) (p : ℕ → ℂ) (y : ℂ) (j : ℕ) :=
  up p j - if j < r+1 then y * p j else 0

theorem eval_step (x y : ℂ) :
    evalAt (r+1) (step r p y) x = (x-y)*evalAt r p x := by
  unfold evalAt step
  simp only [sub_mul, sum_sub_distrib]
  have h1 : ∑ j ∈ range (r+1+1), up p j * x^j =
      x * ∑ j ∈ range (r+1), p j * x^j := by
    rw [sum_range_succ', mul_sum]
    simp only [up, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    ring
  have h2 : ∑ j ∈ range (r+1+1), (if j < r+1 then y*p j else 0) * x^j =
      y * ∑ j ∈ range (r+1), p j * x^j := by
    rw [sum_range_succ, mul_sum]
    simp only [lt_self_iff_false, ite_false, zero_mul, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_left (mem_range.mp hi), mul_assoc]
  rw [h1, h2]

theorem step_bound {y : ℂ} (hy : ‖y‖=1) :
    weight (r+1) (step r p y) ≤ 2 * weight r p := by
  unfold weight step
  refine (sum_le_sum (fun i _ => norm_sub_le _ _)).trans ?_
  rw [sum_add_distrib, two_mul]
  apply le_of_eq
  congr 1
  · rw [sum_range_succ']
    simp [up]
  · rw [sum_range_succ]
    simp only [lt_self_iff_false, ite_false, norm_zero, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (mem_range.mp hj), norm_mul,hy,one_mul]

theorem make_coefficients (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ r) :
    ∃ p, weight r p ≤ 2^r ∧ ∀ x, evalAt r p x = diff E z x := by
  classical
  induction E using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨fun i => if i=0 then 1 else 0, ?_, ?_⟩
    · simpa [weight, sum_range_succ'] using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=r))
    · intro x
      simp [evalAt,diff]
  | @insert i E hi ih =>
    rw [card_insert_of_notMem hi] at hE
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨p,hp,hh⟩ := ih (r:=r)
        (fun j hj => hz j (mem_insert_of_mem hj)) (by omega)
      refine ⟨step r p (z i), ?_, ?_⟩
      · rw [pow_succ']
        exact (step_bound (hz i (mem_insert_self _ _))).trans
          (mul_le_mul_of_nonneg_left hp (by norm_num))
      · intro x
        rw [eval_step, hh, diff, diff, prod_insert hi]

theorem normalize_filter (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ r)
    (hd : 1 ≤ ‖diff E z 1‖) :
    ∃ p, evalAt r p 1 = 1 ∧ weight r p ≤ 2^r ∧ ∀ i ∈ E, evalAt r p (z i) = 0 := by
  obtain ⟨p,hp,he⟩ := make_coefficients hz hE
  have h0 : diff E z 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd)
  have hh (x : ℂ) : evalAt r (fun j => (diff E z 1)⁻¹ * p j) x =
      (diff E z 1)⁻¹ * diff E z x := by
    rw [← he x, evalAt, evalAt, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  refine ⟨fun j => (diff E z 1)⁻¹ * p j, ?_, ?_, ?_⟩
  · rw [hh,inv_mul_cancel₀ h0]
  · refine le_trans ?_ hp
    apply sum_le_sum
    intro i _
    rw [norm_mul,norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd)
  · intro i hi
    have hzero : diff E z (z i) = 0 := prod_eq_zero hi (sub_self _)
    rw [hh, hzero, mul_zero]

theorem short_test (hδ : 0 ≤ δ) (hsmall : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ R) (hf : fits E z a δ M R r)
    (htorus : (∀ i ∈ E, z i ≠ 1) → E.card ≤ r ∧ 1 ≤ ‖diff E z 1‖) :
    feasible a δ M R r ↔ ∀ i ∈ E, z i ≠ 1 := by
  apply criterion hδ hsmall hz hE hf
  intro h
  exact normalize_filter hz (htorus h).1 (htorus h).2

end QV.Arthur
