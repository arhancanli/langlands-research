import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Push

namespace QV.Paired
open Matrix

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

theorem span_detects (S : Set (Matrix ι ι k)) (span : Submodule.span k S = ⊤)
    {Y : Matrix ι ι k} (hy : Y ≠ 0) : ∃ P ∈ S, trace (P * Y) ≠ 0 := by
  by_contra! h
  apply hy
  apply ext_iff_trace_mul_left.mpr
  intro A
  rw [mul_zero, trace_zero]
  have ha : A ∈ Submodule.span k S := by rw [span]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul,trace_add,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_mul_assoc,trace_smul,hx,smul_zero]

/-- A trace test commuting with Frobenius descends to coinvariants. -/
theorem kills_difference (F : (Matrix ι ι k)ˣ) (P X : Matrix ι ι k)
    (comm : P * F.val = F.val * P) :
    trace (P * (F.val * X * F.inv - X)) = 0 := by
  rw [mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, comm,
    Matrix.mul_assoc F.val P X]
  exact sub_eq_zero.mpr (trace_units_conj F (P * X))

/-- The two choices of a lift differ by Y in cocycle value. At least one
has a nonzero class, even if the characteristic divides the matrix size. -/
theorem select_value (S : Set (Matrix ι ι k)) (span : Submodule.span k S = ⊤)
    (F : Matrix ι ι k → (Matrix ι ι k)ˣ)
    (comm : ∀ P ∈ S, P * (F P).val = (F P).val * P)
    (Z : Matrix ι ι k → Matrix ι ι k)
    {Y : Matrix ι ι k} (hy : Y ≠ 0) :
    ∃ P ∈ S, ∃ W, (W = Z P ∨ W = Z P + Y) ∧
      ∀ X, W ≠ (F P).val * X * (F P).inv - X := by
  obtain ⟨P,hP,t⟩ := span_detects S span hy
  have step (W : Matrix ι ι k) (h : trace (P * W) ≠ 0) (X : Matrix ι ι k) :
      W ≠ (F P).val * X * (F P).inv - X := by
    rintro rfl
    exact h (kills_difference _ _ _ (comm P hP))
  by_cases hz : trace (P * Z P) = 0
  · exact ⟨P,hP,_,Or.inr rfl,step _ (by rw [mul_add,trace_add,hz,zero_add]; exact t)⟩
  · exact ⟨P,hP,_,Or.inl rfl,step _ hz⟩

omit [Fintype ι] [DecidableEq ι] in
/-- For a pairing with a nonzero diagonal entry, a scalar multiple in
the image of the transpose difference has zero scalar. -/
theorem diagonal_obstruction (C X : Matrix ι ι k) (i : ι) (hi : C i i ≠ 0)
    (a : k) (h : a • C = X.transpose - X) : a = 0 := by
  have h' := congrArg (fun M : Matrix ι ι k => M i i) h
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.transpose_apply,sub_self] at h'
  exact (mul_eq_zero.mp h').resolve_right hi

end QV.Paired
