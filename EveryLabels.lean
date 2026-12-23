import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

noncomputable section
namespace QV.Every

open Function

variable {ι K : Type*}

/-- Distinct cyclic twists force the coefficient permutation to be trivial. -/
theorem all_fixed (σ : ι → ι) (x : ι → K) (hx : Injective x)
    (hσ : ∀ i, x (σ i) = x i) : ∀ i, σ i = i :=
  fun i => hx (hσ i)

theorem unique_fixed_commutes (σ μ : ι → ι) (i : ι)
    (h : σ i = i) (hu : ∀ j, σ j = j → j=i) (hc : ∀ j, σ (μ j) = μ (σ j)) :
    μ i = i := by
  apply hu
  exact (hc i).trans (congrArg μ h)

theorem three_labels (σ : Fin 3 → Fin 3) (x : Fin 3 → K)
    (h : σ 1 = 2) (hinv : Involutive σ)
    (fixed : ∀ i, x (σ i) = x i)
    (split : ¬ ∀ i, x i = x 0) :
    (∀ i, σ i = i ↔ i=0) ∧ x 1=x 2 ∧ x 1≠x 0 := by
  have h' : σ 2 = 1 := h ▸ hinv 1
  have h0 : σ 0 = 0 := by
    rcases show σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 from by omega with hz | hz | hz
    · exact hz
    · have ht := hinv.injective (hz.trans h'.symm)
      exact False.elim (by omega)
    · have ht := hinv.injective (hz.trans h.symm)
      exact False.elim (by omega)
  have ht : x 1 = x 2 := (fixed 1).symm.trans (congrArg x h)
  refine ⟨?_,ht,?_⟩
  · intro i
    fin_cases i <;> simp [h, h', h0]
  · intro hn
    apply split
    intro i
    fin_cases i <;> simp [← ht, hn]

/-- If individual multipliers are unique, a block and its twisted copy
cannot have that same multiplier unless the twist is quadratic. -/
theorem multiplier_sign [Group K] (x a : K) (h : x^2*a=a) : x^2=1 := by
  exact mul_right_cancel (h.trans (one_mul a).symm)

theorem plane_disjoint (a b c d : ℤ) (hab : a<b) (hcd : c<d)
    (hs : a+b=c+d) (hd : a≠c) :
    a+c<a+d ∧ a+c<b+c ∧ a+d≠b+c ∧ a+d<b+d ∧ b+c<b+d := by
  omega

theorem plane_product (a b c d : ℤ) (hab : a<b) (hcd : c<d)
    (hs : a+b=c+d) (hd : a≠c) :
    [a+c,a+d,b+c,b+d].Nodup := by
  simp [List.nodup_cons]
  omega

theorem traceless_labels (a b : ℤ) (hab : a<b) :
    [a-b,0,b-a].Nodup := by
  simp [List.nodup_cons]
  omega

end QV.Every
