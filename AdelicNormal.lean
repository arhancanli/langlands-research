import AdelicPairs
import AdelicIndex
import Mathlib.GroupTheory.Solvable

noncomputable section
namespace QV.Adelic

open scoped commutatorElement

variable {G V P A : Type*} [Group G] [Group V] [Group P] [Group A]

theorem derived_lifts (ρ : G →* V) (R : P →* V)
    (hs : ∀ p, ∃ x, ρ x = R p) (hw : PairWidth P) (n : ℕ) :
    ∀ p, ∃ x ∈ derivedSeries G n, ρ x = R p := by
  induction n with
  | zero =>
    intro p
    obtain ⟨x,hx⟩ := hs p
    exact ⟨x,trivial,hx⟩
  | succ n ih =>
    intro p
    obtain ⟨a,b,c,d,h⟩ := hw p
    obtain ⟨x,hx,ex⟩ := ih a
    obtain ⟨y,hy,ey⟩ := ih b
    obtain ⟨z,hz,ez⟩ := ih c
    obtain ⟨w,hw',ew⟩ := ih d
    rw [derivedSeries_succ]
    exact ⟨⁅x,y⁆ * ⁅z,w⁆, Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator hx hy)
      (Subgroup.commutator_mem_commutator hz hw'), by
       rw [map_mul, map_commutatorElement, map_commutatorElement, ex, ey, ez, ew,
         ← map_commutatorElement, ← map_commutatorElement, ← map_mul, h]⟩

theorem solvable_restriction [Group.IsSolvable A] (ρ : G →* V) (R : P →* V)
    (hs : ∀ p, ∃ x, ρ x = R p) (hw : PairWidth P) (f : G →* A) :
    ∀ p, ∃ x ∈ f.ker, ρ x = R p := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := A)
  intro p
  obtain ⟨x,hx,ex⟩ := derived_lifts ρ R hs hw n p
  have he := (map_derivedSeries_le_derivedSeries f n) (show f x ∈ (derivedSeries G n).map f from ⟨x,hx,rfl⟩)
  rw [hn] at he
  exact ⟨x,he,ex⟩

theorem coprime_restriction [Finite A] (ρ : G →* V) (R : P →* V)
    (hs : ∀ p, ∃ x, ρ x = R p) (f : G →* A) {p : ℕ}
    (hc : p.Coprime (Nat.card A))
    (hg : Subgroup.closure {x : P | Primary p x} = ⊤) :
    ∀ t, ∃ x ∈ f.ker, ρ x = R t := by
  have inc : ⊤ ≤ (f.ker.map ρ).comap R := by
    rw [← hg, Subgroup.closure_le]
    rintro u ⟨j,hj⟩
    obtain ⟨x, hx⟩ := hs u
    have horder : ρ (x ^ Nat.card A) ∈ f.ker.map ρ :=
      ⟨x ^ Nat.card A, by change f (x ^ Nat.card A) = 1; rw [map_pow, pow_card_eq_one'], rfl⟩
    rw [map_pow, hx] at horder
    have hz : (Nat.card A).Coprime (orderOf (R u)) :=
      (hc.symm.pow_right j).of_dvd_right
        (orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hj,map_one]))
    exact Subgroup.zpowers_le.mpr horder (mem_zpowers_pow_iff.mpr hz)
  exact fun t => inc (show t ∈ (⊤ : Subgroup P) from trivial)

end QV.Adelic
