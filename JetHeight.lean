import Mathlib.Algebra.BigOperators.Group.List.Basic

noncomputable section
namespace QV.Jet

/-! Every factor in a monomial is recorded by its positive series
order and root height. Equality in the height bound forces equality
in every factor. This is used for the coefficient of order p. -/

abbrev Term := List (ℕ × ℕ)
def ht (v : Term) : ℕ := (v.map Prod.snd).sum
def ord (v : Term) : ℕ := (v.map Prod.fst).sum

theorem total_height (j : ℕ) (v : Term) (b : ∀ a ∈ v, a.2 ≤ j*a.1) :
    ht v ≤ j * ord v := by
  induction v with
  | nil => simp [ht,ord]
  | cons a v ih =>
    have h := ih (fun x hx => b x (List.mem_cons_of_mem _ hx))
    have d := b a (List.mem_cons_self)
    simp only [ht,ord,List.map_cons,List.sum_cons,Nat.mul_add] at h ⊢
    exact Nat.add_le_add d h

theorem extremal_factors (j : ℕ) (v : Term) (b : ∀ a ∈ v, a.2 ≤ j*a.1)
    (e : j * ord v ≤ ht v) : ∀ a ∈ v, a.2 = j*a.1 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have sub : ∀ x ∈ v, x.2 ≤ j*x.1 := fun x hx => b x (List.mem_cons_of_mem _ hx)
    have h := total_height j v sub
    have d := b a (List.mem_cons_self)
    have ee : j*a.1 + j*ord v ≤ a.2 + ht v := by
      simpa only [ht,ord,List.map_cons,List.sum_cons,Nat.mul_add] using e
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    exact ih sub (by omega) x hm

theorem top_coefficient (j p r : ℕ) (v : Term) (b : ∀ a ∈ v, a.2 ≤ j*a.1)
    (t : ord v = p) (pos : 0 < r) (root : ht v + 1 = j*p + r) :
    r = 1 ∧ (∀ a ∈ v, a.2 = j*a.1) := by
  have c := total_height j v b
  rw [t] at c
  exact ⟨by omega,extremal_factors j v b (by rw [t]; omega)⟩

theorem order_at_first_extension (p n : ℕ) (prime : 1 < p)
    (positive : 0 < n) (jump : p^n ≤ p) : n = 1 := by
  by_contra h
  have esp : p^2 ≤ p^n := Nat.pow_le_pow_right (by omega) (by omega)
  have step : p^1 < p^2 := Nat.pow_lt_pow_right prime (by decide)
  rw [pow_one] at step
  omega

end QV.Jet
