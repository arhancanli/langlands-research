import PairedBruhat
import Mathlib.Algebra.Module.BigOperators

noncomputable section
namespace QV.Paired

open Matrix

variable (k : Type*) [Field k] [Fintype k]
variable {V : Type*} [AddCommGroup V] [DistribMulAction (GL (Fin 2) k) V]

def simple (v : V) : V := ∑ a : k, (up a * swap k) • v

theorem simple_sub (v w : V) : simple k (v - w) = simple k v - simple k w := by
  simp [simple,smul_sub,Finset.sum_sub_distrib]

theorem simple_row (v : V) (fix : ∀ a : k, up a • v = v) (b : k) (hb : b ≠ 0) :
    (∑ a : k, (up a * swap k) • ((up b * swap k) • v)) =
      cross b hb • simple k v := by
  unfold simple
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (reindex b hb) _ _ ?_
  intro a
  rw [← mul_smul, open_cell a b hb, mul_smul, fix, mul_smul]

theorem simple_square [DecidableEq k] (v : V) (fix : ∀ a : k, up a • v = v) :
    simple k (simple k v) = Fintype.card k • v +
      ∑ b : k, if hb : b ≠ 0 then cross b hb • simple k v else 0 := by
  let S (b : k) := ∑ a : k, (up a * swap k) • ((up b * swap k) • v)
  have h₀ : S 0 = Fintype.card k • v := by
    simp only [S, ← mul_smul, closed_cell, fix, Finset.sum_const, Finset.card_univ]
  have h : simple k (simple k v) = ∑ b : k, S b := by
    simp only [simple, Finset.smul_sum, S]
    exact Finset.sum_comm
  rw [h, ← Finset.add_sum_erase Finset.univ S (Finset.mem_univ 0), h₀]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun b : k => if hb : b ≠ 0 then cross b hb • simple k v else 0) (Finset.mem_univ 0)]
  simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hn := (Finset.mem_erase.mp hb).1
  rw [dite_eq_left hn]
  exact simple_row k v fix b hn

/-- An additive coefficient group suffices. The only scalar
condition for injectivity is absence of residue-cardinality torsion. -/
theorem simple_kernel (noq : ∀ x : V, Fintype.card k • x = 0 → x = 0)
    (v : V) (fix : ∀ a : k, up a • v = v) (h : simple k v = 0) : v = 0 := by
  classical
  have e := simple_square k v fix
  rw [h] at e
  apply noq
  have hz : simple k (0 : V) = 0 := by simp [simple]
  simp [hz] at e
  exact e.symm

theorem simple_injective (noq : ∀ x : V, Fintype.card k • x = 0 → x = 0)
    (v w : V) (hv : ∀ a : k, up a • v = v) (hw : ∀ a : k, up a • w = w)
    (h : simple k v = simple k w) : v = w := by
  apply sub_eq_zero.mp
  apply simple_kernel k noq
  · intro a
    rw [smul_sub, hv, hw]
  · rw [simple_sub, h, sub_self]

end QV.Paired
