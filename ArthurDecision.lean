import ArthurSignal
import Mathlib.Tactic.NormNum

/-! Test only a high consecutive interval of degree totals. -/
noncomputable section
namespace QV.Arthur
open Finset

variable {ι κ : Type*} {E : Finset ι} {B : Finset κ} {z : ι → ℂ} {y : κ → ℂ}
  {a : ℕ → ℂ} {δ : ℝ} {M R r : ℕ}

def fits (E : Finset ι) (z : ι → ℂ) (a : ℕ → ℂ) (δ : ℝ) (M R r : ℕ) :=
  ∀ k, M ≤ k → k < M + R + r → ‖signal E z k - a k‖ ≤ δ

def trial (a : ℕ → ℂ) (δ : ℝ) (M R r : ℕ) : Prop :=
  ∃ j, j ≤ r ∧ ∃ u : Fin j → ℂ, (∀ i, ‖u i‖=1) ∧
    1 ≤ ‖diff univ u 1‖ ∧ fits univ u a δ M R r

theorem both (h₁ : fits E z a δ M R r) (h₂ : fits B y a δ M R r)
    (hE : E.card ≤ R) (hB : B.card ≤ r) (k : ℕ)
    (hk : M ≤ k) (hk' : k < M + E.card + B.card) :
    ‖signal E z k - signal B y k‖ ≤ 2*δ := by
  rw [← sub_sub_sub_cancel_right (signal E z k) (signal B y k) (a k), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₁ k hk (by omega)) (h₂ k hk (by omega)))

theorem small (hδ : 0 ≤ δ)
    (h : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hE : E.card ≤ R) (hB : B.card ≤ r) :
    2*δ * 4^B.card * 10^E.card * (5/4)^(M+B.card) < 1 := by
  have hu : 2*δ * 4^B.card * 10^E.card * (5/4)^(M+B.card) =
      2*δ * 5^B.card * 10^E.card * (5/4)^M := by
    rw [pow_add, show (5:ℝ) = 4*(5/4) by norm_num, mul_pow]
    ring
  rw [hu]
  refine lt_of_le_of_lt ?_ h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hE)
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hB) (by positivity)

theorem certify (hδ : 0 ≤ δ)
    (h : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hE : E.card ≤ R) (hz : ∀ i ∈ E, ‖z i‖ = 1) (hf : fits E z a δ M R r)
    (ht : trial a δ M R r) : ∀ i ∈ E, z i ≠ 1 := by
  obtain ⟨j,hj,u,hu,hd,hf'⟩ := ht
  have hb : (univ : Finset (Fin j)).card ≤ r := by simpa using hj
  intro i hi
  exact fixed_contradiction (A:=10) (b:=5/4) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) hz (fun i _ => hu i) (both hf hf' hE hb)
    (small hδ h hE hb) hd hi

theorem test_iff {d : ℕ} {u : Fin d → ℂ} (hδ : 0 ≤ δ)
    (h : 2 * δ * 5^r * 10^R * (5/4)^M < 1)
    (hd : d ≤ R) (hu : ∀ i, ‖u i‖ = 1) (hf : fits univ u a δ M R r)
    (htorus : (∀ i, u i ≠ 1) → d ≤ r ∧ 1 ≤ ‖diff univ u 1‖) :
    trial a δ M R r ↔ ∀ i, u i ≠ 1 := by
  constructor
  · intro ht i
    exact certify hδ h (by simpa using hd) (fun i _ => hu i) hf ht i (mem_univ _)
  · intro hh
    exact ⟨d,(htorus hh).1,u,hu,(htorus hh).2,hf⟩

end QV.Arthur
