import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Complex.Basic

noncomputable section
namespace QV.Angle

open Subgroup

variable {G : Type*} [Group G] [Finite G] (H K : Subgroup G)

theorem normal_orbit [K.Normal] : H.relIndex K ∣ H.index := by
  have he : H.relIndex K * K.index = K.relIndex H * H.index := by
    rw [← index_inf,inf_comm,index_inf]
  have hf : K.relIndex H * (H ⊔ K).index = K.index := by
    rw [← relIndex_sup_right H K]
    exact relIndex_mul_index le_sup_right
  refine ⟨(H ⊔ K).index,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (show K.relIndex H ≠ 0 from index_ne_zero_of_finite))
  rw [← he, ← hf, mul_left_comm]

theorem subnormal_orbit (hs : K.IsSubnormal) : H.relIndex K ∣ H.index := by
  induction hs with
  | top => simp
  | step U V hv _ hn ih =>
    have h := normal_orbit (H.subgroupOf V) (U.subgroupOf V)
    rw [relIndex_subgroupOf hv] at h
    exact dvd_trans h ih

theorem odd_orbit (h : Odd H.index) (hs : K.IsSubnormal) :
    Odd (H.relIndex K) := h.of_dvd_nat (subnormal_orbit H K hs)

theorem odd_determinant {d : ℕ} (hd : Odd d) {z : ℂ} (hz : z ≠ 0) :
    (-1:ℂ)^d*z ≠ z := by
  rw [hd.neg_one_pow,neg_one_mul]
  intro h
  apply hz
  exact neg_eq_self.mp h

end QV.Angle
