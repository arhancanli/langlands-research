import Mathlib.Tactic.NormNum

/-! Order constraints from the rows in Booker (2006), (2.10).
These theorems concern integers. No analytic hypotheses are encoded as axioms.
The coordinates are the signed orders at a single point, positive at zeros.
The seven A5 rows and the remaining five rows separate into two blocks. -/
namespace QV.Orders

structure Adjoint where
  t : Int
  b : Int
  c : Int
  d : Int
  e : Int

namespace Adjoint
variable (a : Adjoint)
def U := a.t + a.d
def R := a.b + a.c
def P := a.b + a.d + a.e
def W := a.c + a.d + a.e
def S := a.b + a.c + a.d
def regular := a.t + 3*a.b + 3*a.c + 4*a.d + 5*a.e
def valid := 0 ≤ a.t ∧ 0 ≤ a.e ∧ 0 ≤ a.U ∧ 0 ≤ a.R ∧
  0 ≤ a.P ∧ 0 ≤ a.W ∧ 0 ≤ a.S

theorem excess : a.W - a.P - a.R = -2*a.b := by
  unfold W P R; omega

theorem pole_iff : a.b < 0 ↔ a.P + a.R < a.W := by
  have := a.excess; omega

/-- Simultaneous lower bounds for a pole of any positive order. -/
theorem forced (h : a.valid) {k : Int} (_hk : 0 < k) (hb : a.b = -k) :
    2*k ≤ a.W ∧ k ≤ a.U + a.e ∧ 4*k ≤ a.regular ∧
    (a.W = 2*k ↔ a.P = 0 ∧ a.R = 0) := by
  unfold valid U R P W S at h
  unfold W U regular P R
  omega

/-- All minimal regular-order vectors are determined, including higher orders. -/
theorem minimum (h : a.valid) {k : Int} (_hk : 0 < k) (hb : a.b = -k) :
    a.regular = 4*k ↔ a.t = 0 ∧ a.c = k ∧ a.d = k ∧ a.e = 0 := by
  unfold valid U R P W S at h
  unfold regular
  omega

theorem sharp (k : Int) (hk : 0 < k) :
    ∃ a : Adjoint, a.valid ∧ a.b = -k ∧ a.W = 2*k ∧
      a.U + a.e = k ∧ a.regular = 4*k := by
  refine ⟨⟨0,-k,k,k,0⟩, ?_⟩
  simp [valid,U,R,P,W,S,regular]
  omega

/-- It suffices to check the excess only at multiple zeros of W
that are also zeros of at least one of U and the degree-five row. -/
theorem filtered (h : a.valid) :
    0 ≤ a.b ↔ (2 ≤ a.W → 0 < a.U ∨ 0 < a.e → a.W ≤ a.P + a.R) := by
  unfold valid U R P W S at h
  unfold W U P R
  omega

end Adjoint

structure Spin where
  x : Int
  y : Int
  z : Int
  w : Int

namespace Spin
variable (s : Spin)
def C := s.z + s.w
def U := s.x + s.C
def V := s.y + s.C
def R := s.x + s.y + s.w
def valid := 0 ≤ s.w ∧ 0 ≤ s.C ∧ 0 ≤ s.U ∧ 0 ≤ s.V ∧ 0 ≤ s.R

theorem forced (h : s.valid) {k : Int} (_hk : 0 < k) (hx : s.x = -k) :
    k ≤ s.C ∧ s.V + s.w = 2*k + s.U + s.R ∧
    (k ≤ s.w ∨ (k < s.V ∧ 0 < s.y ∧ 0 < s.z)) := by
  unfold valid U V R C at h
  unfold U V R C
  omega

theorem simple_obstruction :
    ∃ s : Spin, s.valid ∧ s.x = -1 ∧ s.w = 1 ∧
      s.C = 1 ∧ s.U = 0 ∧ s.V = 1 ∧ s.R = 0 := by
  refine ⟨⟨-1,0,0,1⟩,?_⟩
  norm_num [valid, U, V, R, C]

theorem no_six_obstruction :
    ∃ s : Spin, s.valid ∧ s.x = -1 ∧ s.w = 0 ∧ s.V = 2 := by
  refine ⟨⟨-1,1,1,0⟩,?_⟩
  norm_num [valid, U, V, R, C]

end Spin
end QV.Orders
