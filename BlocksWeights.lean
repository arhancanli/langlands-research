import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Cast.Basic

/-! Weight restrictions imposed by an outermost pair in a symplectic system.
h=d-1 is the largest weight with one fixed label. -/
namespace QV.Blocks

def slot (e : ℕ) (x : ℤ) : Prop := ∃ j : ℕ, j < e ∧ x = 1 - e + 2*j
def neighbor (d e : ℕ) : Prop := d % 2 ≠ e % 2 ∧ d ≤ e+1

theorem lower_slot (d e : ℕ) (hd : 2 ≤ d) :
    slot e (d-2 : ℤ) ↔ neighbor d e := by
  unfold slot neighbor
  constructor
  · rintro ⟨i,hi,ha⟩
    omega
  · intro h
    exact ⟨(d+e-3)/2,by omega,by omega⟩

theorem upper_slot (d e : ℕ) :
    slot e (-(d : ℤ)) ↔ d % 2 ≠ e % 2 ∧ d+1 ≤ e := by
  unfold slot
  constructor
  · rintro ⟨i,hi,ha⟩
    omega
  · intro h
    exact ⟨(e-d-1)/2,by omega,by omega⟩

theorem either_side {d e : ℕ} {x : ℤ} (hd : 2 ≤ d) (he : slot e x)
    (h : ((d : ℤ)-1)+x = -1 ∨ -((d : ℤ)-1)+x = -1) :
    neighbor d e := by
  rcases h with h|h
  · have := (upper_slot d e).mp (show slot e (-(d : ℤ)) by rwa [show -(d : ℤ) = x by omega])
    unfold neighbor
    omega
  · exact (lower_slot d e hd).mp (by rwa [show (d-2 : ℤ) = x by omega])

theorem same_label {x h : ℤ} (hl : -h < x) (hr : x < h) :
    h + x ≠ 0 ∧ h + x ≠ -2 ∧ -h + x ≠ 0 := by omega

theorem square_terms {h : ℤ} (hh : 1 ≤ h) :
    0 < h+h ∧ -h-h ≤ -2 := by omega

theorem max_neighbor {d e : ℕ} (he : e ≤ d) (h : neighbor d e) : e+1 = d := by
  unfold neighbor at h
  omega

theorem long_cost {d e m n : ℕ} (hd : 3 ≤ d) (he : e ≤ d) (h : neighbor d e)
    (hm : 0 < m) (hn : 0 < n) (hm' : d % 2 = 1 → 2 ≤ m) (hn' : e % 2 = 1 → 2 ≤ n) :
    8 ≤ m*d + n*e := by
  have hde := max_neighbor he h
  by_cases hp : d % 2 = 1
  · have h₁ := Nat.mul_le_mul (hm' hp) hd
    have h₂ := Nat.mul_le_mul hn (show 2 ≤ e by omega)
    omega
  · have h₁ := Nat.mul_le_mul hm (show 4 ≤ d by omega)
    have h₂ := Nat.mul_le_mul (hn' (by omega)) (show 3 ≤ e by omega)
    omega

theorem one_long_string {d : ℕ} (h : neighbor d 1) : d ≤ 2 := by
  unfold neighbor at h
  omega

end QV.Blocks
