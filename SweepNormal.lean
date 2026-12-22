import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
namespace QV.Sweep

/-! The affine action on Lagrange multipliers. The normal
bundle of the attracting chart may have any finite rank. -/

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def move (M : V ≃ₗ[k] V) (b c : V →ₗ[k] k) : V →ₗ[k] k :=
  (c - b).comp M.symm.toLinearMap

theorem move_apply (M : V ≃ₗ[k] V) (b c : V →ₗ[k] k) (v : V) :
    move M b c (M v) = c v - b v := by simp [move]

theorem preserves_test (M : V ≃ₗ[k] V) (b c : V →ₗ[k] k) (v : V) (f : k) :
    f + b v + move M b c (M v) = f + c v := by
  rw [move_apply, add_assoc, add_sub_cancel]

theorem move_unique (M : V ≃ₗ[k] V) (b c d : V →ₗ[k] k) (f : k)
    (h : ∀ v, f + b v + d (M v) = f + c v) :
    d = move M b c := by
  ext w
  obtain ⟨v, rfl⟩ := M.surjective w
  apply add_left_cancel (a := f + b v)
  rw [h, preserves_test]

theorem move_comp (M N : V ≃ₗ[k] V) (b d c : V →ₗ[k] k) :
    move N d (move M b c) = move (M.trans N) (b + d.comp M.toLinearMap) c := by
  ext w
  obtain ⟨v,rfl⟩ := (M.trans N).surjective w
  rw [move_apply, LinearEquiv.trans_apply, move_apply, move_apply]
  simp [sub_sub]

theorem move_inverse (M : V ≃ₗ[k] V) (b c : V →ₗ[k] k) :
    move M.symm (-b.comp M.symm.toLinearMap) (move M b c) = c := by
  ext w
  rw [show w = M.symm (M w) from (M.symm_apply_apply w).symm]
  rw [move_apply, move_apply]
  simp

-- At the fixed point the zero multiplier moves to the orbit.
theorem zero_image (M : V ≃ₗ[k] V) (b : V →ₗ[k] k) (w : V) :
    move M b 0 w = -b (M.symm w) := by simp [move]

theorem zero_stabilizer (M : V ≃ₗ[k] V) (b : V →ₗ[k] k) :
    move M b 0 = 0 ↔ b = 0 := by
  constructor
  · intro h
    ext x
    have he := move_apply M b 0 x
    rw [h] at he
    simpa using he.symm
  · rintro rfl
    ext x
    simp [move]

theorem projection_slice (D : V →ₗ[k] k) (g : k → V)
    (h : ∀ x, D (g x) = x) (v : V) :
    ∃ u, D u = 0 ∧ v = u + g (D v) :=
  ⟨v - g (D v), by rw [map_sub, h, sub_self], (sub_add_cancel _ _).symm⟩

end QV.Sweep
