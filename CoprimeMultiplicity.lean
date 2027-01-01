import PairedDetect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.GroupTheory.OrderOfElement

namespace QV.Coprime
open Matrix

variable {k I : Type*} [Field k] [DecidableEq k] [Fintype I] [DecidableEq I]
    {p : ℕ} [CharP k p]

theorem good_count (hp : p.Prime) (s : Multiset k) (nz : s.sum ≠ 0) :
    ∃ a ∈ s, p.Coprime (s.count a) := by
  by_contra! h
  obtain ⟨t,rfl⟩ := Multiset.exists_smul_of_dvd_count s
    (k := p) (fun a ha => by
      by_contra e
      exact h a ha (hp.coprime_iff_not_dvd.mpr e))
  rw [Multiset.sum_nsmul,← Nat.cast_smul_eq_nsmul k,CharP.cast_eq_zero k p,zero_smul] at nz
  exact nz rfl

/-- A prescribed coset need not contain regular semisimple elements.
One full primary block of multiplicity prime to p suffices. -/
theorem coset_block (hp : p.Prime) (S : Set (Matrix I I k))
    (span : Submodule.span k S = ⊤) {g : Matrix I I k} (ng : g ≠ 0)
    (split : ∀ y ∈ S, (y*g).charpoly.Splits) :
    ∃ y ∈ S, ∃ a ∈ (y*g).charpoly.roots, p.Coprime ((y*g).charpoly.roots.count a) := by
  obtain ⟨y,hy,nz⟩ := QV.Paired.span_detects S span ng
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (split y hy)] at nz
  exact ⟨y,hy,good_count hp _ nz⟩

variable {G : Type*} [CommGroup G] {s d : ℕ}

/-- A scalar tame character on this block can attain any requested
determinant value of p-power order, within the same bound. -/
theorem block_character (hd : p.Coprime d) (z : G) (hz : z ^ (p^s) = 1) :
    ∃ x : G, x ^ (p^s) = 1 ∧ x ^ d = z := by
  have cop : d.Coprime (orderOf z) :=
    (hd.symm.pow_right s).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hz)
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime cop
  refine ⟨z^a,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  · rw [← pow_mul,Nat.mul_comm,pow_mul,ha]

end QV.Coprime
