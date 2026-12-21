import Orders

/-! Signed orders of the ordinary and spin constituents. -/
namespace QV.NormOrders
open QV.Orders

def poles (n : ℤ) := max (-n) 0

theorem ordinary (a : Adjoint) (h : a.valid) :
    poles a.b + poles a.c + poles a.d ≤ a.U + a.e + a.t ∧
    poles a.b + poles a.c ≤ a.U + a.e ∧ poles a.d ≤ a.t := by
  unfold Adjoint.valid Adjoint.U Adjoint.R Adjoint.P Adjoint.W Adjoint.S at h
  unfold poles Adjoint.U
  omega

theorem binary (s : Spin) (h : s.valid) :
    poles s.x ≤ s.C ∧ poles s.y ≤ s.C ∧ poles s.z ≤ s.w ∧
    poles s.x + poles s.y ≤ s.C + s.w := by
  unfold Spin.valid Spin.U Spin.V Spin.C Spin.R at h
  unfold poles Spin.C
  omega

theorem binary_split (s : Spin) (h : s.valid) :
    poles s.x + poles s.y + poles s.z ≤ s.C + s.w := by
  unfold Spin.valid Spin.U Spin.V Spin.C Spin.R at h
  unfold poles Spin.C
  omega

theorem ordinary_rows_sharp (k : ℤ) (hk : 0 ≤ k) :
    ∃ a : Adjoint, a.valid ∧ poles a.b = k ∧ a.U = k ∧ a.e = 0 := by
  refine ⟨⟨0,-k,k,k,0⟩,?_⟩
  simp [poles,Adjoint.valid,Adjoint.U,Adjoint.R,Adjoint.P,Adjoint.W,Adjoint.S]
  omega

theorem binary_rows_sharp (k : ℤ) (hk : 0 ≤ k) :
    ∃ s : Spin, s.valid ∧ poles s.x = k ∧ s.C = k ∧ s.w = 0 := by
  refine ⟨⟨-k,k,k,0⟩,?_⟩
  simp [poles,Spin.valid,Spin.U,Spin.V,Spin.C,Spin.R]
  omega

end QV.NormOrders
