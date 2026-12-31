import SystemsNorm
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QV.Systems

open Matrix

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

theorem scalar_of_full_span {S : Set (Matrix I I k)}
    (span : Submodule.span k S = ⊤) (x : Matrix I I k)
    (c : ∀ a ∈ S, a * x = x * a) :
    ∃ z : k, scalar I z = x := by
  change x ∈ Set.range (scalar I)
  rw [← Matrix.center_eq_range, Semigroup.mem_center_iff]
  intro b
  have h : b ∈ Submodule.span k S := by rw [span]; trivial
  induction h using Submodule.span_induction with
  | mem y hy => exact c y hy
  | zero => rw [zero_mul, mul_zero]
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul u a _ ha => rw [Matrix.smul_mul, Matrix.mul_smul, ha]

theorem transferred_scalar {G Z : Type} [Group G] [Fintype G] [CommGroup Z]
    (op : G → (Z →* Z)) (mul : ∀ g h : G, ∀ z : Z, op (g*h) z = op g (op h z))
    (act : Z → Matrix I I k) (z : Z) {S : Set (Matrix I I k)}
    (span : Submodule.span k S = ⊤)
    (compat : ∀ a ∈ S, ∃ g, ∀ u, a * act u = act (op g u) * a) :
    ∃ c : k, scalar I c = act (transfer op z) := by
  apply scalar_of_full_span span
  intro a ha
  obtain ⟨g,hg⟩ := compat a ha
  rw [hg, transfer_invariant op z g mul]

theorem ratios_excluded {K J : Type} [Field K] {q : K} (hq : q ≠ 1)
    {v : J → K} (h : ∀ i j, v i = v j) (hn : ∀ i, v i ≠ 0) (i j : J) :
    v i / v j ≠ q := by
  rw [h i j, div_self (hn j)]
  exact Ne.symm hq

theorem no_cross_ratio {K : Type} [Field K] {a b q u : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (_hu : u ≠ 0)
    (avoid : u^2 ≠ q*b/a) : (a*u) / (b*u⁻¹) ≠ q := by
  intro h
  apply avoid
  field_simp at h ⊢
  exact h

end QV.Systems
