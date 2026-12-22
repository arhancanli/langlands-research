import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.NormNum

noncomputable section
namespace QV.Tower3

/-! A single specialization for all conjugates. The finite set of
allowed values can be strictly smaller than the coefficient field. -/

open MvPolynomial Fintype Finset
variable {K : Type*} [Field K] {n : ℕ}

theorem nonvanishing (P : MvPolynomial (Fin n) K) (S : Finset K)
    (hp : P ≠ 0) (hd : P.totalDegree < S.card) :
    ∃ f : Fin n → K, (∀ i, f i ∈ S) ∧ eval f P ≠ 0 := by
  classical
  by_contra! he
  have h := schwartz_zippel_totalDegree hp S
  have all : ((piFinset fun _ : Fin n => S).filter fun f => eval f P = 0) =
      (piFinset fun _ : Fin n => S) :=
    filter_true_of_mem (fun f hf => he f (mem_piFinset.mp hf))
  have hs : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hd
  have he' : (P.totalDegree : ℚ≥0) < S.card := by exact_mod_cast hd
  rw [all, card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self (pow_ne_zero n hs.ne')] at h
  exact (not_lt.mpr h) ((div_lt_one₀ hs).mpr he')

theorem simultaneous {I : Type*} [Fintype I] (P : I → MvPolynomial (Fin n) K)
    (S : Finset K) (d : ℕ) (hp : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).totalDegree ≤ d)
    (hS : Fintype.card I * d < S.card) :
    ∃ f : Fin n → K, (∀ j, f j ∈ S) ∧ ∀ i, eval f (P i) ≠ 0 := by
  have hn : (∏ i, P i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hp i
  have hx : (∏ i, P i).totalDegree < S.card := by
    apply lt_of_le_of_lt (totalDegree_finsetProd univ P)
    apply lt_of_le_of_lt (sum_le_sum (fun i (_ : i ∈ univ) => hd i))
    simpa using hS
  obtain ⟨f,hf,hf'⟩ := nonvanishing _ S hn hx
  rw [map_prod] at hf'
  exact ⟨f,hf, fun i => prod_ne_zero_iff.mp hf' i (mem_univ _)⟩

end QV.Tower3
