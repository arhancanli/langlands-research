import TriangleNecessary
import TriangleFill

noncomputable section
namespace QV.Triangle

/-! Exact classification for positive ordered gaps and all degrees
at least two, with a sharp uniform threshold for the gap ratio. -/

theorem equal_gaps (a m : ℕ) (hm : 2 ≤ m) : ¬ interval a a m := by
  rintro ⟨L,hL,T,d⟩
  obtain ⟨o,u,i,j,w,_,_⟩ := d.full (show 0 < L from hL)
  cases o
  · have z := (d.unique w (show cell m false 0 2 by simp [cell,hm])
      w (show cell m false 1 1 by simp [cell];omega) (by simp [Nat.two_mul,Nat.add_assoc])).2.2.1
    omega
  · have z := (d.unique w (show cell m true 2 0 by simp [cell,hm])
      w (show cell m true 1 1 by simp [cell];omega) (by simp [Nat.two_mul,Nat.add_assoc])).2.2.1
    omega

theorem classification (a b m : ℕ) (ha : 0<a) (hab : a ≤ b) (hm : 2 ≤ m) :
    interval a b m ↔ a < b ∧ allowed m (b/a) (b%a) := by
  constructor
  · intro d
    have lt : a < b := by
      rcases Nat.eq_or_lt_of_le hab with rfl|lt
      · exact (equal_gaps _ _ hm d).elim
      · exact lt
    exact ⟨lt,necessary a b m ha lt hm d⟩
  · exact fun ⟨lt,h⟩ => sufficient ha lt h

theorem numerical (a b m : ℕ) (ha : 0<a) (hab : a ≤ b) (hm : 2 ≤ m) :
    interval a b m ↔
      a < b ∧ ((b/a+1)%(m+1) ≤ (b/a+1)/(m+1) ∨
        (b%a=0 ∧ (b/a)%(m+1) ≤ (b/a)/(m+1))) := by
  rw [classification a b m ha hab hm,allowed,quotient _ _ (by omega),quotient _ _ (by omega)]

theorem above_threshold (a b m : ℕ) (ha : 0<a) (hab : a < b)
    (h : m*(m+1) ≤ b/a+1) : interval a b m :=
  sufficient ha hab (large_ratio _ _ _ h)

theorem immediately_below (m : ℕ) (hm : 2 ≤ m) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ b/a+2=m*(m+1) ∧ ¬ interval a b m := by
  let q := m*(m+1)-2
  have lo : 6 ≤ m*(m+1) := Nat.mul_le_mul hm (show 3 ≤ m+1 by omega)
  have eq : q+2=m*(m+1) := by dsimp [q];omega
  refine ⟨2,2*q+1,by omega,by omega,by omega,?_⟩
  intro d
  have bad := necessary 2 (2*q+1) m (by omega) (by omega) hm d
  rw [show (2*q+1)/2=q by omega,show (2*q+1)%2=1 by omega] at bad
  rcases bad with h|⟨h,_⟩
  · have no := last_forbidden (m+1) (by omega)
    rw [Nat.add_sub_cancel,show m*(m+1)-1=q+1 by omega] at no
    exact no h
  · omega

end QV.Triangle
