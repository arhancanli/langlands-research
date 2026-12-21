import ArthurWeights

/-! Trace estimates. The trace identity, individual cohomology bounds and
    the estimate for smaller degrees enter as hypotheses. -/
noncomputable section
namespace QV.Arthur
open Finset

def cost (g s D S : ℝ) := (6*g+5+s)*D+S

theorem counts {g s D S Q : ℝ} (hQ : 1 ≤ Q) (hD : 0 ≤ D)
    {a b h₀ h₁ rest : ℂ} (ht : (Q:ℂ)^2 * (a-b) = h₁ - h₀ + rest)
    (hzero : ‖h₀‖ ≤ D) (hone : ‖h₁‖ ≤ ((2*g+s)*D+S)*Q)
    (hrest : ‖rest‖ ≤ (4+4*g)*D*Q) :
    ‖a-b‖ ≤ cost g s D S / Q := by
  have hQ' : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have he := norm_add_le (h₁ - h₀) rest
  rw [← ht, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ'] at he
  have h := he.trans ((add_le_add (norm_sub_le h₁ h₀) le_rfl).trans
    (add_le_add (add_le_add hone hzero) hrest))
  rw [le_div_iff₀ hQ']
  apply le_of_mul_le_mul_right _ hQ'
  unfold cost
  linarith only [h, mul_le_mul_of_nonneg_left hQ hD]

variable {ι κ : Type*} {E : Finset ι} {z : ι → ℂ} {a b : ℕ → ℂ}
  {g s D S u ε δ : ℝ} {M R r : ℕ}

def prime_estimates (g s D S u : ℝ) (v b : ℂ) (n : ℕ) :=
  ∃ h₀ h₁ rest : ℂ,
    ((u^n:ℝ):ℂ)^2 * (v-b) = h₁ - h₀ + rest ∧
    ‖h₀‖ ≤ D ∧ ‖h₁‖ ≤ ((2*g+s)*D+S)*u^n ∧
    ‖rest‖ ≤ (4+4*g)*D*u^n

theorem estimated (hu : 1 ≤ u) (hD : 0 ≤ D) (hcost : 0 ≤ cost g s D S)
    (hd : cost g s D S / u^M + ε ≤ δ)
    (hpr : ∀ n, M ≤ n → n < M+R+r →
      prime_estimates g s D S u (signal E z n) (b n) n)
    (hread : ∀ n, M ≤ n → n < M+R+r → ‖b n - a n‖ ≤ ε) :
    fits E z a δ M R r := by
  intro n hm hn
  obtain ⟨x,y,t,he,hx,hy,ht⟩ := hpr n hm hn
  have h := counts (one_le_pow₀ hu) hD he hx hy ht
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hl := h.trans (div_le_div_of_nonneg_left hcost
    (pow_pos hp _) (pow_le_pow_right₀ hu hm))
  rw [← sub_add_sub_cancel (signal E z n) (b n) (a n)]
  exact (norm_add_le _ _).trans ((add_le_add hl (hread n hm hn)).trans hd)

theorem prime_test (hδ : 0 ≤ δ) (hsmall : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hu : 1 ≤ u) (hD : 0 ≤ D) (hcost : 0 ≤ cost g s D S)
    (hd : cost g s D S / u^M + ε ≤ δ)
    (hpr : ∀ n, M ≤ n → n < M+R+r →
      prime_estimates g s D S u (signal E z n) (b n) n)
    (hread : ∀ n, M ≤ n → n < M+R+r → ‖b n - a n‖ ≤ ε)
    (hz : ∀ i ∈ E, ‖z i‖=1) (hE : E.card ≤ R)
    (htorus : (∀ i ∈ E, z i ≠ 1) → E.card ≤ r ∧ 1 ≤ ‖diff E z 1‖) :
    feasible a δ M R r ↔ ∀ i ∈ E, z i ≠ 1 :=
  short_test hδ hsmall hz hE (estimated hu hD hcost hd hpr hread) htorus

end QV.Arthur
