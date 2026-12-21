import ArthurDecision

noncomputable section
namespace QV.Arthur
open Finset
open scoped ComplexConjugate
variable {ι : Type*} {E : Finset ι} {z : ι → ℂ} {a p : ℕ → ℂ}
  {δ C : ℝ} {M R r : ℕ}

def evalAt (r : ℕ) (p : ℕ → ℂ) (x : ℂ) :=
  ∑ j ∈ range (r+1), p j * x ^ j

def weight (r : ℕ) (p : ℕ → ℂ) := ∑ j ∈ range (r+1), ‖p j‖

def residual (r : ℕ) (p a : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ range (r+1), p j * a (n+j)

theorem evaluation (n : ℕ) : residual r p (signal E z) n =
    wave E z (fun i => evalAt r p (z i)) n := by
  unfold residual signal wave evalAt
  simp only [mul_sum, sum_mul, one_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem weighted_error {ι : Type*} {I : Finset ι} {f g : ι → ℂ}
    (hc : ∑ i ∈ I, ‖f i‖ ≤ C) (hδ : 0 ≤ δ) (hg : ∀ i ∈ I, ‖g i‖ ≤ δ) :
    ‖∑ i ∈ I, f i * g i‖ ≤ C * δ := by
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_right hc hδ)))
  rw [sum_mul]
  exact sum_le_sum (fun i hi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _))

theorem residual_error (hδ : 0 ≤ δ) (hf : fits E z a δ M R r)
    (hc : weight r p ≤ C) {n : ℕ} (hn : M ≤ n) (hR : n < M+R) :
    ‖residual r p (signal E z) n - residual r p a n‖ ≤ C * δ := by
  unfold residual
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  apply weighted_error hc hδ
  intro j hj
  rw [mem_range] at hj
  exact hf _ (by omega) (by omega)

def shiftWeight (r : ℕ) (p : ℕ → ℂ) (x : ℂ) :=
  evalAt r p x * (conj x)^r

theorem place {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    shiftWeight r p x * x ^ (n+r) = evalAt r p x * x ^ n := by
  rw [shiftWeight, pow_add]
  calc
    _ = evalAt r p x * x^n * ((conj x)^r * x^r) := by ring
    _ = _ := by rw [downshift hx, mul_one]

theorem back_error (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hz : ∀ i ∈ E, ‖z i‖=1)
    (hE : E.card ≤ R) (hf : fits E z a δ M R r) (hc : weight r p ≤ C)
    (hr : ∀ n, M ≤ n → n < M+R → ‖residual r p a n‖ ≤ C * δ)
    {n : ℕ} (hn : n ≤ r) :
    ‖wave E z (fun i => shiftWeight r p (z i)) n‖ ≤
      2 * (C*δ) * 10^R * (5/4)^(M+r) := by
  have hw (k : ℕ) (hk : M+r ≤ k) (hk' : k < M+r+E.card) :
      ‖wave E z (fun i => shiftWeight r p (z i)) k‖ ≤ 2 * (C*δ) := by
    have h1 := residual_error (n:=k-r) hδ hf hc (by omega) (by omega)
    have h2 := hr (k-r) (by omega) (by omega)
    have eq : wave E z (fun i => shiftWeight r p (z i)) k =
        residual r p (signal E z) (k-r) := by
      rw [evaluation]
      apply sum_congr rfl
      intro i hi
      simpa only [Nat.sub_add_cancel (show r ≤ k by omega)]
        using (place (p:=p) (r:=r) (hz i hi) (k-r))
    rw [eq, two_mul]
    simpa only [sub_add_cancel] using
      (norm_add_le _ _).trans (add_le_add h1 h2)
  have h := backwards (A:=10) (b:=5/4) (n:=n) (by norm_num)
    (by norm_num) (by norm_num) (by positivity) hz hw (by omega)
  refine h.trans ?_
  apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hE) (by positivity)

end QV.Arthur
