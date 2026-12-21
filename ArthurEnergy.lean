import ArthurLinear

noncomputable section
namespace QV.Arthur
open Finset
open scoped ComplexConjugate
variable {ι : Type*} {E : Finset ι} {z : ι → ℂ} {a p : ℕ → ℂ}
  {δ C : ℝ} {M R r : ℕ}

theorem reverse_product {x : ℂ} (hx : ‖x‖=1) {j : ℕ} (hj : j ≤ r) :
    (conj x)^r * x^(r-j) = (conj x)^j := by
  rw [show (conj x)^r = (conj x)^j*(conj x)^(r-j) by rw [← pow_add,Nat.add_sub_of_le hj],
    mul_assoc, downshift hx, mul_one]

theorem energy_id (hz : ∀ i ∈ E, ‖z i‖=1) :
    (∑ j ∈ range (r+1), conj (p j) *
       wave E z (fun i => shiftWeight r p (z i)) (r-j)) =
      ((∑ i ∈ E, ‖evalAt r p (z i)‖^2 : ℝ) : ℂ) := by
  unfold wave
  simp only [mul_sum]
  rw [sum_comm, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hu (x : ℂ) : conj (evalAt r p x) =
      ∑ j ∈ range (r+1), conj (p j * x^j) := by rw [evalAt,map_sum]
  rw [hu, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [shiftWeight, map_mul, map_pow]
  rw [mul_assoc (evalAt r p (z i)), reverse_product (hz i hi)
    (show j ≤ r by rw [mem_range] at hj; omega)]
  ring

theorem energy_residual (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hz : ∀ i ∈ E, ‖z i‖=1)
    (hE : E.card ≤ R) (hf : fits E z a δ M R r) (hc : weight r p ≤ C)
    (hr : ∀ n, M ≤ n → n < M+R → ‖residual r p a n‖ ≤ C * δ) :
    (∑ i ∈ E, ‖evalAt r p (z i)‖^2) ≤
      2 * δ * C^2 * 10^R * (5/4)^(M+r) := by
  have h' : ∑ j ∈ range (r+1), ‖conj (p j)‖ ≤ C := by
    simpa only [weight, Complex.norm_conj] using hc
  have h := weighted_error (g:=fun j =>
    wave E z (fun i => shiftWeight r p (z i)) (r-j)) h'
    (by positivity : 0 ≤ 2 * (C*δ) * 10^R * (5/4:ℝ)^(M+r))
    (fun j _ => back_error hδ hC hz hE hf hc hr (Nat.sub_le r j))
  rw [energy_id hz, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  refine h.trans_eq ?_
  ring

def feasible (a : ℕ → ℂ) (δ : ℝ) (M R r : ℕ) : Prop :=
  ∃ p : ℕ → ℂ, evalAt r p 1 = 1 ∧ weight r p ≤ 2^r ∧
    ∀ n, M ≤ n → n < M+R → ‖residual r p a n‖ ≤ 2^r * δ

theorem no_fixed (hδ : 0 ≤ δ) (hsmall : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ R)
    (hf : fits E z a δ M R r) (h : feasible a δ M R r) :
    ∀ i ∈ E, z i ≠ 1 := by
  obtain ⟨p,hp,hc,hr⟩ := h
  have he := energy_residual hδ (by positivity) hz hE hf hc hr
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul, show (2:ℝ)^2=4 by norm_num] at he
  have hs : 2 * δ * 4^r * 10^R * (5/4)^(M+r) < 1 := by
    rw [pow_add]
    nth_rw 1 [show (5:ℝ) = 4*(5/4) by norm_num] at hsmall
    rw [mul_pow] at hsmall
    linarith only [hsmall]
  intro i hi heq
  have x := (single_le_sum (f:=fun i => ‖evalAt r p (z i)‖^2)
    (fun _ _ => sq_nonneg _) hi).trans_lt (he.trans_lt hs)
  rw [heq, hp, norm_one, one_pow] at x
  exact lt_irrefl _ x

theorem if_vanish (hδ : 0 ≤ δ) (hf : fits E z a δ M R r)
    (hp : evalAt r p 1 = 1) (hc : weight r p ≤ 2^r) (hv : ∀ i ∈ E, evalAt r p (z i) = 0) :
    feasible a δ M R r := by
  refine ⟨p, hp, hc, ?_⟩
  intro n hn hn'
  have hh := residual_error hδ hf hc hn hn'
  have hd : residual r p (signal E z) n = 0 := by
    rw [evaluation]
    apply sum_eq_zero
    intro i hi
    simp only [hv i hi, zero_mul]
  simpa only [hd, zero_sub, norm_neg] using hh

theorem criterion (hδ : 0 ≤ δ) (hsmall : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ R) (hf : fits E z a δ M R r)
    (ht : (∀ i ∈ E, z i ≠ 1) → ∃ p, evalAt r p 1 = 1 ∧
      weight r p ≤ 2^r ∧ ∀ i ∈ E, evalAt r p (z i) = 0) :
    feasible a δ M R r ↔ ∀ i ∈ E, z i ≠ 1 := by
  refine ⟨no_fixed hδ hsmall hz hE hf, fun h => ?_⟩
  obtain ⟨p,hp,hc,hv⟩ := ht h
  exact if_vanish hδ hf hp hc hv

end QV.Arthur
