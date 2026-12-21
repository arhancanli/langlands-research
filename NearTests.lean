import NearBasis
import NearDifference

/-!
Only top coefficients need residue-field data. H is the proper kernel
of the nonzero leading character, after nonzero scalar multiplication.
The first-layer extraction takes differences of consecutive unit values.
-/
namespace QV.Nearby
open Module
variable {R F k : Type*} [CommRing R] [Field F] [Field k] [Algebra F k]
  [Fintype F] [Fintype k] {x : k} {r : ℕ}

theorem detect_scale (hx : x≠0) (ho : orderOf x=Fintype.card k - 1)
    (hr : r+1 < Fintype.card F)
    (H : Submodule F k) (hh : H ≠ ⊤)
    (S : AddSubgroup R) (c : ℕ → R) (u : ℕ → R)
    (ht : ∀ i : ℕ, i < finrank F k →
      ((r+1).factorial : R) * (u i)^(r+1) * c (r+1) ∈ S → (x^i)^(r+1) ∈ H) :
    ∃ i : ℕ, i < finrank F k ∧ ∃ j : ℕ, j ≤ r ∧
      response c (r+1) (u i*(1+j+1)) - response c (r+1) (u i*(1+j)) ∉ S := by
  by_contra! he
  apply hh (common_span hx ho (Nat.succ_pos _) hr H _)
  exact fun i hi => ht i hi (extract_scale S c (u i) r (he i hi))

theorem detect_shift (hx : x≠0) (ho : orderOf x=Fintype.card k - 1)
    (H : Submodule F k) (hh : H ≠ ⊤)
    (S : AddSubgroup R) (c : ℕ → R) (u : ℕ → R)
    (ht : ∀ i : ℕ, i < finrank F k →
      ((r+1).factorial : R) * u i * c (r+1) ∈ S → x^i ∈ H) :
    ∃ i : ℕ, i < finrank F k ∧ ∃ j : ℕ, j ≤ r ∧
      response c (r+1) (1+j+u i) - response c (r+1) (1+j) ∉ S := by
  by_contra! he
  apply hh (common_span hx ho Nat.one_pos Fintype.one_lt_card H _)
  intro i hi
  rw [pow_one]
  exact ht i hi (extract_shift S c (u i) r (he i hi))

end QV.Nearby
