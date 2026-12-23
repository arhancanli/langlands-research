import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Ring.Int.Defs

noncomputable section
namespace QV.Sextic

/-- All weights are translated by a common shift when the analytic
normalization changes. A pair and a triple may be tested at different
embeddings. -/
def Avoids (total : ℤ) (pairs triples : Set ℤ) : Prop :=
  (∀ s ∈ pairs, 3*s ≠ total) ∧ (∀ s ∈ triples, 2*s ≠ total)

theorem coprime_test (w : ℤ) (pairs triples : Set ℤ)
    (hp : w % 3 ≠ 0) (ht : w % 2 ≠ 0) : Avoids w pairs triples := by
  constructor <;> intro s _ <;> omega

theorem integral_shift (w h : ℤ) (P T : Set ℤ) :
    Avoids (w+6*h) ((fun s => s+2*h) '' P) ((fun s => s+3*h) '' T) ↔
    Avoids w P T := by
  constructor
  · rintro ⟨hp,ht⟩
    constructor
    · intro s hs
      have he := hp (s+2*h) ⟨s,hs,rfl⟩
      omega
    · intro s hs
      have he := ht (s+3*h) ⟨s,hs,rfl⟩
      omega
  · rintro ⟨hp,ht⟩
    constructor
    · rintro _ ⟨s,hs,rfl⟩
      dsimp only
      have he := hp s hs
      omega
    · rintro _ ⟨s,hs,rfl⟩
      dsimp only
      have he := ht s hs
      omega

theorem pair_gap (p q : ℤ) (h : 3*p ≠ p+q) : q-2*p ≠ 0 := by omega

theorem triple_gap (p q : ℤ) (h : 2*p ≠ p+q) : q-p ≠ 0 := by omega

theorem three_gap (a b c : ℤ) (h : 3*c ≠ a+b+c) : a+b-2*c ≠ 0 := by omega

theorem determinant_ordering (a b c : ℤ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨
    (b < a ∧ a < c) ∨ (b < c ∧ c < a) ∨
    (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by
  omega

theorem forced_pair (a b c d e f m : ℤ)
    (ha : a+f = m) (hb : b+e = m) (hc : c+d = m) :
    3*(a+f) = a+b+c+d+e+f := by omega

theorem twisted_weights (a b x y : ℤ) (u v : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (u : ℤ) * x = 0) (k : (v : ℤ) * y = 0) :
    (b+y)-(a+x) = b-a := by
  have hx : x = 0 := (mul_eq_zero.mp h).resolve_left (by omega)
  have hy : y = 0 := (mul_eq_zero.mp k).resolve_left (by omega)
  omega


end QV.Sextic
