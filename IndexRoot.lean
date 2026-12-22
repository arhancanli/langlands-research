import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Index

/- Any simple reflection fixing the toral part can be skipped.
Along the other reflections the root subgroup coordinate can
be chosen uniquely, including over a field of characteristic two. -/
variable {K I A : Type*} [Field K]

theorem unique_parameter (h v : K) (hh : h ≠ 0) :
    ∃! x, v + h*x = 0 := by
  have h0 : v + h*((-v) / h) = 0 := by
    rw [mul_div_cancel₀ (-v) hh, add_neg_cancel]
  refine ⟨(-v)/h,h0,?_⟩
  intro y hy
  apply mul_left_cancel₀ hh
  exact add_left_cancel (hy.trans h0.symm)

def reflect (step : I → A → A) (l : List I) (x : A) : A :=
  l.foldl (fun a i => step i a) x

theorem realize_word (step : I → A → A) (P : A → Prop)
    (value : I → A → K) (coefficient : I → A → K)
    (fixed : ∀ i x, value i x = 0 → step i x = x)
    (change : ∀ i x, P x → value i x ≠ 0 →
      ∀ t, coefficient i x + value i x * t = 0 → P (step i x))
    (l : List I) (x : A) (hx : P x) : P (reflect step l x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih =>
    change P (reflect step l (step i x))
    apply ih
    by_cases hi : value i x = 0
    · rwa [fixed i x hi]
    obtain ⟨t, ht, _⟩ := unique_parameter _ (coefficient i x) hi
    exact change i x hx hi t ht

/- The pairing condition is phrased on the orbit. A spanning
family provides this condition without assumptions on the prime. -/
theorem find_leg (step : I → A → A) (P : A → Prop)
    (value : I → A → K) (coefficient : I → A → K) (highest : A → K)
    (fixed : ∀ i x, value i x = 0 → step i x = x)
    (change : ∀ i x, P x → value i x ≠ 0 →
      ∀ t, coefficient i x + value i x * t = 0 → P (step i x))
    (x : A) (hx : P x) (nonzero : ∃ i, value i x ≠ 0)
    (span : (∀ l, highest (reflect step l x) = 0) → ∀ i, value i x = 0) :
    ∃ y, P y ∧ highest y ≠ 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := nonzero
  apply hi
  apply span _ i
  intro l
  by_contra he
  exact hn ⟨_,realize_word step P value coefficient fixed change l x hx,he⟩

theorem unique_jet (c a : K) (hc : c ≠ 0) : ∃! v, a - v*c = 0 := by
  obtain ⟨x,hx,hu⟩ := unique_parameter (-c) a (neg_ne_zero.mpr hc)
  exact ⟨x,by change a - x*c = 0; rw [sub_eq_add_neg,mul_comm,← neg_mul]; exact hx,
    fun y h => hu y (by change a + (-c)*y = 0; rw [neg_mul,mul_comm,← sub_eq_add_neg]; exact h)⟩

end QV.Index
