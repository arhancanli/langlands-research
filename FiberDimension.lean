import FiberWeight
import FiberTwist
import Mathlib.Data.Finset.Max

/-! Numerical implications of the two geometric dimension bounds.
The inputs about cohomological support and tangent dimensions are explicit. -/
namespace QV.Fiber
open Finset Module LinearMap
variable {U : Type*} [Fintype U] [Nonempty U]

def fiberBound (b z : U → ℕ) : ℤ :=
  univ.sup' univ_nonempty (fun u => (b u : ℤ) - z u)

theorem attained (b z : U → ℕ) (D : ℤ) (low : 0 ≤ D)
    (high : D ≤ fiberBound b z) : ∃ u, z u ≤ b u := by
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := U))
    (fun u => (b u : ℤ) - z u)
  unfold fiberBound at high
  rw [hu] at high
  exact ⟨u,by omega⟩

theorem central_order (b z : U → ℕ) (r s a : ℕ) (D : ℤ)
    (low : 0 ≤ D) (high : D ≤ fiberBound b z)
    (hz : ∀ u, r ≤ z u) (hb : ∀ u, b u ≤ s) (ha : s ≤ a) : r ≤ s ∧ r ≤ a := by
  obtain ⟨u,hu⟩ := attained b z D low high
  have he := (hz u).trans (hu.trans (hb u))
  exact ⟨he,he.trans ha⟩

theorem even_exclusion (b z : U → ℕ) (D : ℤ)
    (high : D ≤ fiberBound b z) (hz : ∀ u, 0 < z u) (hb : ∀ u, b u = 0) :
    D < 0 := by
  by_contra! h
  obtain ⟨u,hu⟩ := attained b z D h high
  exact (hz u).not_ge (hu.trans (hb u).le)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {n : ℕ}

theorem fiber_one_type (F : V →ₗ[k] V)
    (T : U → ((Fin n → V) →ₗ[k] (Fin n → V)))
    (h : ∀ u x (i : Fin n), (∀ l : Fin n, l.val < i.val → x l = 0) → T u x i = F (x i))
    (z : U → ℕ) (r : ℕ) (D : ℤ) (low : 0 ≤ D)
    (high : D ≤ fiberBound (fun u => finrank k
       ↥(T u - (LinearMap.id : (Fin n → V) →ₗ[k] (Fin n → V))).ker) z)
    (hz : ∀ u, r ≤ z u) :
    r ≤ n * finrank k ↥(F - (LinearMap.id : V →ₗ[k] V)).ker := by
  obtain ⟨u,hu⟩ := attained _ z D low high
  exact (hz u).trans (hu.trans (twisted_fixed_bound F (T u) (h u)))

theorem string_inequality {I J : Type*} [Fintype I] [Fintype J]
    (d : I → ℕ) (e : J → ℕ) (m : I → J → ℕ) (r₀ : ℕ)
    (hd : ∀ i, d i % 2 = 0) (he : ∀ j, e j % 2 = 1)
    (H : (∑ i, Fintype.card {a : Fin (d i) // 0 < weight (d i) a}) +
       (∑ j, Fintype.card {a : Fin (e j) // 0 < weight (e j) a}) + r₀ ≤
       ∑ i, ∑ j, Fintype.card (Pairs (d i) (e j)) * m i j) :
    (∑ i, d i / 2) + (∑ j, e j / 2) + r₀ ≤ ∑ i, ∑ j, min (d i) (e j) * m i j := by
  simpa only [count_positive, count_pairs, hd, he, Nat.zero_ne_one, ite_false] using H

end QV.Fiber
