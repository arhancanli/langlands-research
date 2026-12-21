import QuaternionIntegral

/-! Exact deductions from the trace table. The input rows are obtained by
the accompanying point counts. Their multiplicities count geometric classes. -/
namespace QV.Quaternion

structure Row where
  p : ℤ
  a : ℤ
  b : ℤ
  h : ℤ
  m : ℕ

def rows : List Row := [
  ⟨7,0,-92,46,14⟩, ⟨7,0,164,-82,18⟩, ⟨7,4,-188,102,9⟩,
  ⟨7,12,-124,134,6⟩, ⟨7,20,4,198,6⟩, ⟨7,28,196,294,7⟩,
  ⟨13,12,-604,374,12⟩, ⟨13,20,-476,438,16⟩, ⟨13,44,292,822,12⟩,
  ⟨13,52,676,1014,20⟩, ⟨17,4,-1148,582,16⟩, ⟨17,60,644,1478,18⟩,
  ⟨17,68,1156,1734,26⟩, ⟨41,36,-6076,3686,24⟩, ⟨41,92,-2492,5478,8⟩,
  ⟨41,164,6724,10086,28⟩]

def total (p : ℤ) : ℕ := ((rows.filter fun r => r.p == p).map Row.m).sum

def hits (p : ℤ) : ℕ := ((rows.filter fun r => r.p == p && r.a == 4*p).map Row.m).sum

theorem counts :
    ([7,13,17,41].map total = [60,60,60,60]) ∧
    ([7,13,17,41].map hits = [7,20,26,28]) ∧
    ([7,13,17,41].map (fun p => hits p * 32) = [224,640,832,896]) := by decide +kernel

theorem table_input : ∀ r ∈ rows, r.p ≠ 0 ∧ 2*r.h=r.a^2-r.b ∧ r.h ≠ 0 ∧
    ((r.a=4*r.p ∧ r.h=6*r.p^2) ∨
     (r.a=0 ∧ ¬ r.p^2 ∣ r.h) ∨
     ((¬ 2*r.p ∣ r.a) ∧ 4*r.h=8*r.p^2+r.a^2)) := by decide +kernel

variable {K : Type*} [Field K] [CharZero K]

theorem table_persistence (r : Row) (hr : r ∈ rows) {z : K} (hz : z ≠ 0)
    (he : ((r.p : K)*z)^4 - r.a*(r.p*z)^3 + r.h*(r.p*z)^2 -
      (r.p:K)^2*r.a*(r.p*z)+(r.p:K)^4 = 0) :
    (r.a = 4*r.p ∧ z = 1) ∨ (∀ n : ℕ, 0 < n → z^n ≠ 1 ∧ z^n ≠ -1) := by
  obtain ⟨hp,_,_,h⟩ := table_input r hr
  rcases h with ⟨ha,hh⟩ | ⟨ha,hh⟩ | ⟨ha,hh⟩
  · left
    rw [ha,hh] at he
    push_cast at he
    rw [maximal_expression] at he
    have he' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
    exact ⟨ha, mul_left_cancel₀ (Int.cast_ne_zero.mpr hp) (by rw [mul_one,he'])⟩
  · right
    apply zero_row hp hh hz
    simpa [ha] using he
  · right
    exact nonmaximal_row hp ha hh hz he

end QV.Quaternion
