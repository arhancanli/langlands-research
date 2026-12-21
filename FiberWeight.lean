import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Cast.Basic

/-! Weight -1 in a tensor of two Arthur strings. -/
namespace QV.Fiber

def weight (d : ℕ) (i : Fin d) : ℤ := 1 - d + 2*i.val
abbrev Pairs (d e : ℕ) :=
  {p : Fin d × Fin e // weight d p.1 + weight e p.2 = -1}

variable {d e : ℕ}

theorem match_iff (i : Fin d) (j : Fin e) :
    weight d i + weight e j = -1 ↔ 2*(i.val + j.val) + 3 = d+e := by
  unfold weight
  omega

theorem opposite (p : Pairs d e) : d % 2 ≠ e % 2 := by
  have := (match_iff _ _).mp p.property
  omega

theorem unique_partner (hle : d ≤ e) (hp : d % 2 ≠ e % 2) (i : Fin d) :
    ∃! j : Fin e, weight d i + weight e j = -1 := by
  let r := (d + e - 3)/2 - i.val
  have hr : r < e := by unfold r; omega
  refine ⟨⟨r,hr⟩,(match_iff _ _).mpr ?_,?_⟩
  · change 2 * (i.val + r) + 3 = d+e
    unfold r
    omega
  · intro j hj
    have := (match_iff _ _).mp hj
    exact Fin.ext (show j.val = r by unfold r; omega)

theorem count_short (hle : d ≤ e) (hp : d % 2 ≠ e % 2) :
    Fintype.card (Pairs d e) = d := by
  let f : Pairs d e → Fin d := fun p => p.val.1
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i,j⟩,h⟩ ⟨⟨i',j'⟩,h'⟩ he
      change i = i' at he
      subst i'
      have := (unique_partner hle hp i).unique (y₁ := j) (y₂ := j') h h'
      subst j'
      rfl
    · intro i
      obtain ⟨j,hj,_⟩ := unique_partner hle hp i
      exact ⟨⟨(i,j),hj⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f h)).trans (Fintype.card_fin d)

def swapPairs (d e : ℕ) : Pairs d e ≃ Pairs e d where
  toFun p := ⟨p.val.swap,(add_comm _ _).trans p.property⟩
  invFun p := ⟨p.val.swap,(add_comm _ _).trans p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_pairs (d e : ℕ) :
    Fintype.card (Pairs d e) = if d % 2 = e % 2 then 0 else min d e := by
  split
  next h => exact Fintype.card_eq_zero_iff.mpr ⟨fun p => opposite p h⟩
  next h =>
    rcases le_total d e with hde | hed
    · exact (count_short hde h).trans (min_eq_left hde).symm
    · rw [Fintype.card_congr (swapPairs d e), count_short hed (Ne.symm h), min_eq_right hed]

theorem count_positive (d : ℕ) :
    Fintype.card {i : Fin d // 0 < weight d i} = d/2 := by
  let f : {i : Fin d // 0 < weight d i} → Fin (d/2) := fun i =>
    ⟨d - 1 - i.val.val, by have := i.property; unfold weight at this; omega⟩
  have h : Function.Bijective f := by
    constructor
    · intro i j h
      have he : d - 1 - i.val.val = d - 1 - j.val.val := congrArg Fin.val h
      exact Subtype.ext (Fin.ext (by omega))
    · intro i
      let j : Fin d := ⟨d - 1 - i.val, by omega⟩
      have hj : 0 < weight d j := by unfold weight j; simp only; omega
      refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
      change d - 1 - (d - 1 - i.val) = i.val
      omega
  exact (Fintype.card_congr (Equiv.ofBijective f h)).trans (Fintype.card_fin _)

end QV.Fiber
