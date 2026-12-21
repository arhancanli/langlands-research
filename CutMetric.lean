import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Alignment from two mean distances between wild orbits.
Use integral distances after multiplying by the ramification index
of a common finite tame Galois extension. -/
namespace QV.Cut

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

structure OrbitDistance (G X : Type*) [Group G] [MulAction G X] where
  δ : X → X → ℕ
  self : ∀ x, δ x x=0
  sym : ∀ x y, δ x y=δ y x
  ultra : ∀ x y z, δ x z ≤ max (δ x y) (δ y z)
  inv : ∀ (g : G) x y, δ (g • x) (g • y) = δ x y

namespace OrbitDistance

variable (M : OrbitDistance G X)

def total (x z : X) := ∑ g : G, M.δ (g • x) z

def cut (x z : X) (t : ℕ) := ∑ g : G, max t (M.δ (g • x) z)

omit [Fintype G] in
theorem truncate {x y z : X} {t : ℕ} (h : M.δ x y ≤ t) :
    max t (M.δ x z) = max t (M.δ y z) := by
  have a := M.ultra x y z
  have b := M.ultra y x z
  rw [M.sym y x] at b
  omega

theorem translate_cut (x y : X) (a : G) (t : ℕ) :
    M.cut x (a • y) t = M.cut x y t := by
  unfold cut
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun i => ?_
  change _ = max t (M.δ ((a⁻¹*i) • x) y)
  rw [mul_smul]
  rw [← M.inv a⁻¹ (i • x) (a • y),inv_smul_smul]

theorem nearest (x y : X) :
    ∃ a : G, ∀ g : G, M.δ (a • x) y ≤ M.δ (g • x) y := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
    (fun g : G => M.δ (g • x) y) Finset.univ_nonempty
  exact ⟨a,fun g => ha g (Finset.mem_univ g)⟩

theorem nearest_formula (x y : X) (a : G)
    (ha : ∀ g : G, M.δ (a • x) y ≤ M.δ (g • x) y) (t : ℕ) :
    M.cut x y t = M.cut x x (max t (M.δ (a • x) y)) := by
  rw [← M.translate_cut x x a]
  unfold cut
  refine Finset.sum_congr rfl fun g _ => ?_
  have e := M.truncate (z:=g • x) (le_refl (M.δ (a • x) y))
  rw [M.sym (a • x) (g • x),M.sym y (g • x)] at e
  have := ha g
  omega

theorem cut_strict (x : X) {t u : ℕ} (h : t < u) : M.cut x x t < M.cut x x u := by
  refine Finset.sum_lt_sum (fun i _ => max_le_max_right _ h.le) ?_
  exact ⟨1,Finset.mem_univ _,by simp [M.self,h]⟩

theorem cut_min (x y : X) (t : ℕ) : M.cut x x t ≤ M.cut x y t := by
  obtain ⟨a,ha⟩ := M.nearest x y
  rw [M.nearest_formula x y a ha]
  exact Finset.sum_le_sum fun i _ => max_le_max_right _ (le_max_left _ _)

theorem min_center (x y : X) (t : ℕ) (h : M.cut x y t ≤ M.cut x x t) :
    ∃ a : G, M.δ (a • x) y ≤ t := by
  obtain ⟨a,ha⟩ := M.nearest x y
  refine ⟨a,?_⟩
  rw [M.nearest_formula x y a ha] at h
  by_contra! hh
  exact (M.cut_strict x (lt_max_of_lt_right hh)).not_ge h

theorem total_as_cut (x c y : X) (t : ℕ) (hc : M.δ x c ≤ t)
    (hy : ∀ g : G, t ≤ M.δ (g • x) y) : M.total x y = M.cut c y t := by
  unfold total cut
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : M.δ (g • x) (g • c) ≤ t := by rwa [M.inv]
  rw [← M.truncate h, max_eq_right (hy g)]

end OrbitDistance
end QV.Cut
