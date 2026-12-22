import CofiniteJumps
import CofiniteContact

noncomputable section
namespace QV.Cofinite

/-! Combine the jump assignment at two embeddings with the
strict cost comparison. The same theorem applies to the dual
list by reversing the order of the two embeddings. -/

variable {I : Type*} (f : I → ℕ → ℤ)
    (s : I → Bool) (D : ℤ) (H : I → ℤ) (n : ℕ)

def block (b : Bool) (i : I) (x : ℕ) := doubled D (s i) (f i) (b,x)

theorem first_block {u : I} (e : s u = false)
    (w : ∀ i < n, ∀ j < n, f u i - f u j < 2*D) :
    ∀ i < n, ∀ j < n, block f s D false u i < block f s D true u j := by
  intro i a j b
  have := w i a j b
  simp [block,doubled,e,shift]
  omega

theorem second_block {v : I} (e : s v = true)
    (w : ∀ i < n, ∀ j < n, f v i - f v j < 2*D) :
    ∀ i < n, ∀ j < n, block f s D true v i < block f s D false v j := by
  intro i a j b
  have := w i a j b
  simp [block,doubled,e,shift]
  omega

variable [Fintype I]

theorem exchange {u v : I} (e : s u = false) (e' : s v = true)
    (w : ∀ i, ∀ x < n, ∀ y < n, f i x - f i y < 2*D)
    {k : ℕ} (pos : 0 < k) (int : k < 2*n)
    (mincost : ∀ i x y, x+y=k → x≤n → y≤n →
      H i ≤ cost (block f s D false i) (block f s D true i) x y)
    (P Q : ℕ → ℤ)
    (wa : ∀ x ≤ n, ∑ i, initialSum (block f s D false i) x ≤ P x)
    (wb : ∀ y ≤ n, ∑ i, initialSum (block f s D true i) y ≤ Q y)
    (N : ℤ) (realized : ∃ a b, a+b=k ∧ a≤n ∧ b≤n ∧ N = P a + Q b) :
    ∑ i, H i < N := by
  obtain ⟨a,b,h,t,r,rfl⟩ := realized
  exact no_contact _ _ H (first_block _ _ _ _ e (w u))
    (second_block _ _ _ _ e' (w v)) mincost P Q wa wb h t r pos int

end QV.Cofinite
