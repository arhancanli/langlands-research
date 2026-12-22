import TowerDisc
import TowerGrid
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
namespace QV.Tower3

/-! Degree accounting for all conjugate determinant-one cubics.
A trace and its inverse trace each cost at most twice the word length. -/
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}

theorem degree_four (a b : MvPolynomial (Fin n) K) (d : ℕ)
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) :
    (disc a b).totalDegree ≤ 4*d := by
  unfold disc
  have hc (j : ℕ) : totalDegree (j : MvPolynomial (Fin n) K) = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial (Fin n) K), totalDegree_C]
  have c4 : totalDegree (4 : MvPolynomial (Fin n) K) = 0 := hc 4
  have c18 : totalDegree (18 : MvPolynomial (Fin n) K) = 0 := hc 18
  have c27 : totalDegree (27 : MvPolynomial (Fin n) K) = 0 := hc 27
  refine (totalDegree_sub _ _).trans (max_le ?_ (by omega))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_pow a 2
        have := totalDegree_pow b 2
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have := totalDegree_pow a 3
        omega
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_pow b 3
      omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul 18 a
    omega

theorem common_choice {I : Type*} [Fintype I] (a b : I → MvPolynomial (Fin n) K)
    (S : Finset K) (words : n ≤ 8 * Fintype.card I)
    (size : 64 * (Fintype.card I)^2 < S.card)
    (ha : ∀ i, (a i).totalDegree ≤ 2*n) (hb : ∀ i, (b i).totalDegree ≤ 2*n)
    (nz : ∀ i, disc (a i) (b i) ≠ 0) :
    ∃ f : Fin n → K, (∀ j, f j ∈ S) ∧
        ∀ i, disc (eval f (a i)) (eval f (b i)) ≠ 0 := by
  have hs : Fintype.card I * (4 * (2*n)) < S.card := by
    refine lt_of_le_of_lt ?_ size
    calc
      _ ≤ Fintype.card I * (4 * (2*(8 * Fintype.card I))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ words))
      _ = _ := by ring
  obtain ⟨f,hf,hh⟩ := simultaneous (fun i => disc (a i) (b i)) S _ nz
    (fun i => degree_four _ _ _ (ha i) (hb i)) hs
  exact ⟨f,hf,fun i => by simpa [disc] using hh i⟩

end QV.Tower3
