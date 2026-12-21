import PeriodAccelerate
/-! The geometric windows in the residue argument. The input R is the
normalized residue indexed by a positive integer. Its continuation is an
explicit hypothesis, as is the all-orders expansion in the starting disc. -/
noncomputable section
open Finset Metric Set
namespace QV.Period

structure Window where
  support : ℕ → Finset ℕ
  weight : ℕ → ℕ → ℂ
  M : ℝ
  A : ℝ
  hM : 0 < M
  positive : ∀ n m, m ∈ support n → 1 ≤ m
  upper : ∀ n m, m ∈ support n → 1+(m:ℝ) ≤ M * Real.exp (A*n)
  norm : ∀ n, ∑ m ∈ support n, ‖weight n m‖ ≤ M

def average (u : Window) (R : Seq) : Seq :=
  fun n z => ∑ m ∈ u.support n, u.weight n m * R m z

def PolynomialBound (R : Seq) (D : Set ℂ) : Prop :=
  ∀ c : ℂ, ∀ b : ℝ, 0 < b → closedBall c b ⊆ D →
   ∃ (C : ℝ) (P : ℕ), 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
     ∀ z ∈ closedBall c b, ‖R m z‖ ≤ C*(1+(m:ℝ))^P

variable {R : Seq} {D : Set ℂ}

theorem window_holo (u : Window)
    (hR : ∀ m, 1 ≤ m → DifferentiableOn ℂ (R m) D) (n : ℕ) :
    DifferentiableOn ℂ (average u R n) D :=
  DifferentiableOn.fun_sum fun m hm =>
    (hR m (u.positive n m hm)).const_mul (u.weight n m)

theorem window_growth (u : Window) (hR : PolynomialBound R D) :
    LocalGrowth (average u R) D := by
  intro c b hb hsub
  obtain ⟨C,P,hC,h⟩ := hR c b hb hsub
  have hm := u.hM
  refine ⟨P*u.A, u.M*C*u.M^P, by positivity, ?_⟩
  intro n z hz
  unfold average
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ u.support n, ‖u.weight n m‖ * (C*(u.M*Real.exp (u.A*n))^P) := by
      refine sum_le_sum fun m hmem => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((h m (u.positive n m hmem) z hz).trans
         (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (u.upper n m hmem) P)
           hC.le)) (norm_nonneg _)
    _ ≤ u.M * (C*(u.M*Real.exp (u.A*n))^P) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (u.norm n) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (P:ℝ)]
      ring

theorem residue_transfer (ho : IsOpen D) (hc : IsPreconnected D)
    (u : Window) {F : ℂ → ℂ} {q : ℕ → ℝ} {r : ℝ} (hq : Ratios q r)
    (hR : ∀ m, 1 ≤ m → DifferentiableOn ℂ (R m) D)
    (hg : PolynomialBound R D) {c : ℂ} {b : ℝ} (hb : 0 < b)
    (hsub : closedBall c b ⊆ D) (hF : ContinuousOn F (closedBall c b))
    (he : Expansion q (average u R) F (closedBall c b)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ EqOn g F (closedBall c b) :=
  continuation_from_expansion ho hc hq (window_holo u hR) (window_growth u hg) hb hsub hF he

/-- Holomorphic continuation passes through a constant 2 by 2 linear
system. No hypothesis of continuation on either unknown outside U. -/
def ExtendsTo (f : ℂ → ℂ) (U D : Set ℂ) :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ EqOn g f U

theorem separate {a b c d : ℂ} {f g : ℂ → ℂ} {U : Set ℂ}
    (h : a*d-b*c ≠ 0)
    (h1 : ExtendsTo (fun z => a*f z+b*g z) U D)
    (h2 : ExtendsTo (fun z => c*f z+d*g z) U D) :
    ExtendsTo f U D ∧ ExtendsTo g U D := by
  obtain ⟨F,hF,hf⟩ := h1
  obtain ⟨G,hG,hg⟩ := h2
  constructor
  · refine ⟨fun z => (d*F z-b*G z)/(a*d-b*c),
      ((hF.const_mul _).sub (hG.const_mul _)).div_const _, ?_⟩
    intro z hz
    dsimp only
    rw [hf hz,hg hz,div_eq_iff h]
    ring
  · refine ⟨fun z => (a*G z-c*F z)/(a*d-b*c),
      ((hG.const_mul _).sub (hF.const_mul _)).div_const _, ?_⟩
    intro z hz
    dsimp only
    rw [hf hz,hg hz,div_eq_iff h]
    ring

theorem signs {a b : ℂ} {f g : ℂ → ℂ} {U : Set ℂ}
    (h : a^2 ≠ b^2) (h1 : ExtendsTo (fun z => a*f z+b*g z) U D)
    (h2 : ExtendsTo (fun z => b*f z+a*g z) U D) :
    ExtendsTo f U D ∧ ExtendsTo g U D := by
  exact separate (by rw [← pow_two, ← pow_two]; exact sub_ne_zero.mpr h) h1 h2

theorem two_numerators {a b : ℂ} {f g : ℂ → ℂ} {U : Set ℂ}
    (h : a ≠ b) (h1 : ExtendsTo (fun z => f z+g z) U D)
    (h2 : ExtendsTo (fun z => a*f z+b*g z) U D) :
    ExtendsTo f U D ∧ ExtendsTo g U D := by
  apply separate (a := 1) (b := 1) (c := a) (d := b)
  · simp [sub_ne_zero, h.symm]
  · simpa only [one_mul] using h1
  · exact h2

end QV.Period
