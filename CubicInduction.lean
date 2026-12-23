import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

noncomputable section
namespace QV.Cubic

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Unnormalized conjugacy-class sum. The factor from induction has been
cancelled by the order of the cyclic dual group. -/
def delta (g x : G) : ℂ :=
  ∑ u : G, if u⁻¹*x*u=g then 1 else 0

theorem class_partition (x : G) :
    ∑ g : G, delta g x = (Fintype.card G : ℂ) := by
  unfold delta
  rw [sum_comm]
  simp

variable {D : Type*} [AddCommGroup D] [Fintype D] [DecidableEq D]

theorem dual_sum (d t : D) :
    ∑ ψ : AddChar D ℂ, (ψ t)⁻¹ * ψ d =
      if d=t then (Fintype.card D : ℂ) else 0 := by
  simp_rw [mul_comm (Inv.inv _), ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  simp only [AddChar.sum_apply_eq_ite,sub_eq_zero]

/-- An injection for the cyclic subgroup is enough for the counting step. -/
def ind (j : D ↪ G) (x : G) (ψ : AddChar D ℂ) : ℂ :=
  (∑ u : G, ∑ d : D, if j d = u⁻¹*x*u then ψ d else 0) / Fintype.card D

theorem local_delta (j : D ↪ G) (x : G) (t : D) :
    ∑ ψ : AddChar D ℂ, (ψ t)⁻¹ * ind j x ψ = delta (j t) x := by
  unfold ind delta
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div,sum_comm, sum_div]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  have h : ∀ d : D,
      ∑ ψ : AddChar D ℂ, (ψ t)⁻¹ * (if j d = u⁻¹*x*u then ψ d else 0) =
      if d=t then (if j t = u⁻¹*x*u then (Fintype.card D : ℂ) else 0) else 0 := by
    intro d
    by_cases hd : d=t
    · subst d
      by_cases ht : j t=u⁻¹*x*u
      · simpa [ht] using dual_sum t t
      · simp [ht]
    by_cases he : j d=u⁻¹*x*u
    · simpa [hd,he] using dual_sum d t
    · simp [he,hd]
  simp_rw [h]
  have hp : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [ite_div, eq_comm, hp]

theorem induction_formula (D : G → Type*) [∀ g, AddCommGroup (D g)]
    [∀ g, Fintype (D g)] [∀ g, DecidableEq (D g)]
    (j : ∀ g, D g ↪ G) (t : ∀ g, D g) (hj : ∀ g, j g (t g) = g) (x : G) :
    ∑ g : G, ∑ ψ : AddChar (D g) ℂ, (ψ (t g))⁻¹ * ind (j g) x ψ =
       (Fintype.card G : ℂ) := by
  simp_rw [local_delta,hj]
  exact class_partition x

end QV.Cubic
