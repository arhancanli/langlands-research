import Mathlib.Data.ZMod.Basic

noncomputable section
namespace QV.Trial

/-- Multiplicities of top constituents under cyclic restriction fix the
rows. In the three-element orbit the singleton descents each have
column of degree three. -/
theorem triple_fibre (x y u z t v : ℕ)
    (xr : x + y = 1) (ur : u = 1)
    (zr : z + t = 1) (vr : v = 1)
    (xc : x + z = 1) :
    (x,y,u,z,t,v) = (1,0,1,0,1,1) ∨ (x,y,u,z,t,v) = (0,1,1,1,0,1) := by
  simp only [Prod.mk.injEq]
  omega

/-- The quadratic twist exchanges both degree-one labels but fixes
the standard row. The latter has top multiplicity two. -/
theorem fixed_fibre (x y z t u v : ℕ) (xr : x + y = 1)
    (s : t = x) (q : z = y) (fixed : u = v) (last : u + v = 2) :
    (x,y,z,t,u,v) = (1,0,0,1,1,1) ∨ (x,y,z,t,u,v) = (0,1,1,0,1,1) := by
  simp only [Prod.mk.injEq]
  omega

theorem pair_fibre (x y z : ℕ) (h : 2*x = 2) (k : 2*y = 2) (l : 2*z = 2) :
    (x,y,z) = (1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

theorem free_fibre (x y z : ℕ) (h : 6*x = 3*2) (k : 6*y = 3*2) (l : 6*z = 3*2) :
    (x,y,z) = (1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

theorem twisted_label (u : ZMod 3) :
    ∃! j : ZMod 3, u - j = j := by
  refine ⟨2*u, ?_, ?_⟩
  · revert u
    decide
  · revert u
    decide

/-- Restricting the sign of S₃ to the reflection subgroup. -/
theorem restrict_sign (k : ZMod 2) :
    ∃! i : ZMod 2, k + i = 0 := by
  exact ⟨-k,add_neg_cancel k,fun i e => by
    calc
      i = -k + (k + i) := (neg_add_cancel_left k i).symm
      _ = -k := by rw [e,add_zero]⟩

/-- Inversion on a cubic character orbit gives the other translate. -/
theorem exchanged_pair (a i : ZMod 3) (h : -(i : ZMod 3) + a ≠ i) :
    (a-i = i+1 ∧ a-(i+1) = i ∧ a-(i+2) = i+2) ∨
    (a-i = i+2 ∧ a-(i+2) = i ∧ a-(i+1) = i+1) := by
  revert a i
  decide

end QV.Trial
