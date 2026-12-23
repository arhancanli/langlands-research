import WedgeWindow

noncomputable section
namespace QV.Mixed

open QV.Exterior

/-! Every nonconstant four-term progression passes. For a plane,
the two translates at shifts 0 and twice its gap realize this case. -/

def starts : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k+1 => fun n => starts k n + dot (4*k) n

theorem pile_starts (k n : ℕ) :
    piled 1 2 (starts k) n = win 0 (4*k) n := by
  induction k with
  | zero => simp [starts,piled,earlier,win]
  | succ k ih =>
    rw [starts,pile_add,ih,pile_dot,Nat.mul_succ,← win_join,Nat.zero_add]

theorem pile_progression (k n : ℕ) :
    piled k (2*k) (win 0 k) n = win 0 (4*k) n := by
  rw [pile_run,show 2*k=k+k by omega,win_join 0 (k+k) (k+k)]
  rw [show k+k+(k+k)=4*k by omega]

theorem progression (k : ℕ) (hk : 0 < k) : FinitePattern k (2*k) := by
  apply make_finite (win 0 k) (starts k) (win 0 (4*k))
  · simp [win,hk]
  · exact pile_progression k
  · exact pile_starts k
  · intro n; unfold win; split <;> omega
  · refine ⟨4*k,?_⟩
    intro n hn; simp [win,not_lt.mpr hn]

theorem plane_shifts (x y : ℤ) (h : x < y) :
    let k := y-x
    x < y ∧ y < x+2*k ∧ x+2*k < y+2*k ∧
    x+2*k-y=k ∧ y+2*k-(x+2*k)=k ∧ FinitePattern k.toNat (2*k.toNat) := by
  dsimp only
  exact ⟨h,by omega,by omega,by omega,by omega,progression _ (by omega)⟩

end QV.Mixed
