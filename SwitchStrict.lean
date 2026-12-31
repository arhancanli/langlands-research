import SwitchMin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace QV.Switch

open Finset

variable {ι : Type} (f g : ι → ℕ → ℚ) (n : ℕ)

/-- The Hodge contribution of a label after merging two separated lists. -/
def chosen (flip : ι → Prop) [DecidablePred flip] (i : ι) (d : ℕ) : ℚ :=
  if flip i then cost (f i) (g i) (d-n) (min d n)
  else cost (f i) (g i) (min d n) (d-n)

def separated (flip : ι → Prop) : Prop :=
  ∀ i, (flip i → ∀ a < n, ∀ b < n, g i a < f i b) ∧
       (¬flip i → ∀ a < n, ∀ b < n, f i a < g i b)

variable {f g n} {flip : ι → Prop} [DecidablePred flip]

theorem choice_le (sep : separated f g n flip) {a b : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (i : ι) :
    chosen f g n flip i (a+b) ≤ cost (f i) (g i) a b := by
  unfold chosen
  split
  next e => exact cost_min_last ((sep i).1 e) ha hb
  next e => exact cost_min_first ((sep i).2 e) ha hb

theorem choice_lt_somewhere (sep : separated f g n flip) {x y : ι}
    (hx : ¬flip x) (hy : flip y) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hp : 0 < a+b) (hu : a+b < 2*n) :
    ∃ i, chosen f g n flip i (a+b) < cost (f i) (g i) a b := by
  rcases no_shared_allocation hp hu with h|h
  · refine ⟨x, ?_⟩
    simp only [chosen, hx, ↓reduceIte]
    exact cost_more ((sep x).2 hx) hb (min_le_right _ _) (by omega) h
  · refine ⟨y, ?_⟩
    simp only [chosen, hy, ↓reduceIte]
    rw [← cost_swap, ← cost_swap (f y) (g y) a b]
    exact cost_more ((sep y).1 hy) ha (min_le_right _ _) (by omega) h

variable [Fintype ι]

theorem choice_strict_sum (sep : separated f g n flip) {x y : ι}
    (hx : ¬flip x) (hy : flip y) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hp : 0 < a+b) (hu : a+b < 2*n) :
    ∑ i, chosen f g n flip i (a+b) < ∑ i, cost (f i) (g i) a b := by
  obtain ⟨i, hi⟩ := choice_lt_somewhere sep hx hy ha hb hp hu
  exact sum_lt_sum (fun j _ => choice_le sep ha hb j) ⟨i, mem_univ _, hi⟩

/-- Weak admissibility in each block, after multiplying the usual
Newton heights by the number of labels. -/
def lower (f : ι → ℕ → ℚ) (n : ℕ) (N : ℕ → ℚ) : Prop :=
  ∀ a ≤ n, ∑ i, ∑ j ∈ range a, f i j ≤ N a

theorem block_bound {A B : ℕ → ℚ} (hA : lower f n A) (hB : lower g n B)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∑ i, cost (f i) (g i) a b ≤ A a + B b := by
  simp only [cost, sum_add_distrib]
  exact add_le_add (hA a ha) (hB b hb)

theorem interior_strict (sep : separated f g n flip) {x y : ι}
    (hx : ¬flip x) (hy : flip y) {A B : ℕ → ℚ} (hA : lower f n A)
    (hB : lower g n B) {d : ℕ} {z : ℚ} (hp : 0 < d) (hu : d < 2*n)
    (attained : ∃ a ≤ n, ∃ b ≤ n, d = a+b ∧ z = A a + B b) :
    ∑ i, chosen f g n flip i d < z := by
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := attained
  exact (choice_strict_sum sep hx hy ha hb hp hu).trans_le (block_bound hA hB ha hb)

end QV.Switch
