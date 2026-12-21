import NormOrders

/-! Multiplicity in the projective field and in the square root for spin. -/
namespace QV.DivisorFive
open QV.Orders QV.NormOrders

def root (s : Spin) := s.x + s.y + 2*s.z + 3*s.w

theorem spin_identity (s : Spin) : root s = s.R + 2*s.C := by
  unfold root Spin.R Spin.C
  omega

theorem spin_order (s : Spin) (h : s.valid) :
    2*poles s.x ≤ root s ∧ 2*poles s.y ≤ root s ∧
    poles s.z ≤ root s ∧ 2*(poles s.x + poles s.y + poles s.z) ≤ 3*root s := by
  unfold Spin.valid Spin.U Spin.V Spin.C Spin.R at h
  unfold root poles
  omega

theorem spin_minimum (s : Spin) (h : s.valid) {k : ℤ} (_hk : 0 < k) (hx : s.x = -k) :
    root s = 2*k ↔ s.y = k-s.w ∧ s.z = k-s.w ∧ 0 ≤ s.w ∧ s.w ≤ 2*k := by
  unfold Spin.valid Spin.U Spin.V Spin.C Spin.R at h
  unfold root
  omega

theorem spin_minimum_converse (k w : ℤ) (hk : 0 < k) (h0 : 0 ≤ w) (h1 : w ≤ 2*k) :
    ∃ s : Spin, s.valid ∧ s.x = -k ∧ s.w = w ∧ root s = 2*k := by
  refine ⟨⟨-k,k-w,k-w,w⟩,?_⟩
  simp [Spin.valid,Spin.U,Spin.V,Spin.C,Spin.R,root]
  omega

theorem rank_four_minimum (s : Spin) (h : s.valid) {k : ℤ}
    (_hk : 0 < k) (hz : s.z = -k) :
    root s = k ↔ s.x = 0 ∧ s.y = 0 ∧ s.w = k := by
  unfold Spin.valid Spin.U Spin.V Spin.C Spin.R at h
  unfold root
  omega

theorem all_three (k : ℤ) (hk : 0 < k) :
    ∃ s : Spin, s.valid ∧ s.x = -k ∧ s.y = -k ∧ s.z = -k ∧ root s = 2*k := by
  refine ⟨⟨-k,-k,-k,2*k⟩,?_⟩
  simp [Spin.valid,Spin.U,Spin.V,Spin.C,Spin.R,root]
  omega

theorem ordinary_orders (a : Adjoint) (h : a.valid) :
    4*(poles a.b + poles a.c) ≤ a.regular ∧ 5*poles a.d ≤ 2*a.regular := by
  unfold Adjoint.valid Adjoint.U Adjoint.R Adjoint.P Adjoint.W Adjoint.S at h
  unfold Adjoint.regular poles
  omega

theorem ordinary_minimum_even (a : Adjoint) (h : a.valid) {k : ℤ} (_hk : 0 < k)
    (hd : a.d = -2*k) :
    a.regular = 5*k ↔ a.t = 2*k ∧ a.b = k ∧ a.c = k ∧ a.e = k := by
  unfold Adjoint.valid Adjoint.U Adjoint.R Adjoint.P Adjoint.W Adjoint.S at h
  unfold Adjoint.regular
  omega

theorem ordinary_minimum_odd (a : Adjoint) (h : a.valid) {k : ℤ} (_hk : 0 ≤ k)
    (hd : a.d = -(2*k+1)) :
    a.regular = 5*k+3 ↔ a.t = 2*k+1 ∧ a.b = k+1 ∧ a.c = k+1 ∧ a.e = k := by
  unfold Adjoint.valid Adjoint.U Adjoint.R Adjoint.P Adjoint.W Adjoint.S at h
  unfold Adjoint.regular
  omega

theorem ordinary_sharp (k : ℤ) (hk : 0 < k) :
    ∃ a : Adjoint, a.valid ∧ a.d = -k ∧ a.regular = (5*k+1)/2 := by
  let j := k/2
  have ha : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
  rcases ha with he|he
  · refine ⟨⟨k,j,j,-k,j⟩,?_⟩
    simp [Adjoint.valid,Adjoint.U,Adjoint.R,Adjoint.P,Adjoint.W,Adjoint.S,Adjoint.regular]
    omega
  · refine ⟨⟨k,j+1,j+1,-k,j⟩,?_⟩
    simp [Adjoint.valid,Adjoint.U,Adjoint.R,Adjoint.P,Adjoint.W,Adjoint.S,Adjoint.regular]
    omega

end QV.DivisorFive
