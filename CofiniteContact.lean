import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace QV.Cofinite

/-! Prefix costs at a finite family of embeddings. A single
allocation cannot attain the Hodge minimum at all embeddings
when the two blocks exchange their order. All ordinates may be
scaled by a common positive integer before applying this lemma. -/

open Finset

def initialSum (f : ℕ → ℤ) (a : ℕ) := ∑ i ∈ range a, f i

def cost (f g : ℕ → ℤ) (a b : ℕ) := initialSum f a + initialSum g b

theorem initialSum_inc (f : ℕ → ℤ) (a : ℕ) :
    initialSum f (a+1) = initialSum f a + f a := by simp [initialSum,sum_range_succ]

theorem cheaper {n a b : ℕ} {f g : ℕ → ℤ}
    (low : ∀ i < n, ∀ j < n, f i < g j) (ha : a<n) (hb : b+1≤n) :
    cost f g (a+1) b < cost f g a (b+1) := by
  unfold cost
  rw [initialSum_inc,initialSum_inc]
  have := low a ha b hb
  omega

theorem cheaper_flip {n a b : ℕ} {f g : ℕ → ℤ}
    (low : ∀ i < n, ∀ j < n, g i < f j) (ha : a+1≤n) (hb : b<n) :
    cost f g a (b+1) < cost f g (a+1) b := by
  unfold cost
  rw [initialSum_inc,initialSum_inc]
  have := low b hb a ha
  omega

variable {I : Type*} (f g : I → ℕ → ℤ) {n a b k : ℕ} {u v : I}

theorem better
    (lo : ∀ i < n, ∀ j < n, f u i < g u j)
    (hi : ∀ i < n, ∀ j < n, g v i < f v j)
    (hk : a+b=k) (ha : a≤n) (hb : b≤n) (pos : 0<k) (int : k<2*n) :
    ∃ x y i, x+y=k ∧ x≤n ∧ y≤n ∧ cost (f i) (g i) x y < cost (f i) (g i) a b := by
  by_cases q : a<n ∧ 0<b
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt q.2)
    exact ⟨a+1,z,u,by omega,by omega,by omega,cheaper lo q.1 hb⟩
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    exact ⟨z,b+1,v,by omega,by omega,by omega,cheaper_flip hi ha (by omega)⟩

variable [Fintype I] (H : I → ℤ)

theorem summed_strict
    (lo : ∀ i < n, ∀ j < n, f u i < g u j)
    (hi : ∀ i < n, ∀ j < n, g v i < f v j)
    (mincost : ∀ i x y, x+y=k → x≤n → y≤n → H i ≤ cost (f i) (g i) x y)
    (hk : a+b=k) (ha : a≤n) (hb : b≤n) (pos : 0<k) (int : k<2*n) :
    ∑ i, H i < ∑ i, cost (f i) (g i) a b := by
  obtain ⟨x,y,i,hk',hx,hy,e⟩ := better f g lo hi hk ha hb pos int
  apply sum_lt_sum (fun i _ => mincost i a b hk ha hb)
  exact ⟨i,mem_univ _,lt_of_le_of_lt (mincost i x y hk' hx hy) e⟩

theorem no_contact
    (lo : ∀ i < n, ∀ j < n, f u i < g u j)
    (hi : ∀ i < n, ∀ j < n, g v i < f v j)
    (mincost : ∀ i x y, x+y=k → x≤n → y≤n → H i ≤ cost (f i) (g i) x y)
    (P Q : ℕ → ℤ)
    (wa : ∀ x ≤ n, ∑ i, initialSum (f i) x ≤ P x)
    (wb : ∀ y ≤ n, ∑ i, initialSum (g i) y ≤ Q y)
    (hk : a+b=k) (ha : a≤n) (hb : b≤n) (pos : 0<k) (int : k<2*n) :
    ∑ i, H i < P a + Q b := by
  have := summed_strict f g H lo hi mincost hk ha hb pos int
  simp only [cost,sum_add_distrib] at this
  exact lt_of_lt_of_le this (add_le_add (wa a ha) (wb b hb))

end QV.Cofinite
