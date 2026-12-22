import WedgeWindow

noncomputable section
namespace QV.Exterior

/-! Explicit common patterns for all allowed integral gap pairs. -/

theorem fourWindows (a b : ℕ) (ha : 4 ≤ a) (hb : a+4 ≤ b) :
    FinitePattern a b := by
  apply make_finite (win 0 4) (fun n => dot 0 n + dot a n + dot b n + dot (a+b) n)
    (fun n => win 0 4 n + win a 4 n + win b 4 n + win (a+b) 4 n)
  · rfl
  · intro n; simp [win_piled]
  · intro n; simp only [pile_add,pile_dot]
  · intro n; unfold win;split_ifs <;> omega
  · refine ⟨a+b+4,?_⟩
    intro n hn;unfold win;split_ifs <;> omega

theorem step_one (b : ℕ) (hb : 4 ≤ b) : FinitePattern 1 b := by
  apply make_finite (fun n => dot 0 n + dot 2 n) (fun n => dot 0 n + dot b n)
    (fun n => win 0 4 n + win b 4 n)
  · rfl
  · intro n
    unfold dot
    rw [pile_add,pile_run,pile_run,Nat.zero_add,
        show 2+b=b+2 by omega,← win_join 0 2 2,← win_join b 2 2]
    simp only [Nat.reduceAdd,Nat.zero_add]
    omega
  · intro n; rw [pile_add,pile_dot,pile_dot]
  · intro n; exact win_bound hb
  · refine ⟨b+4,?_⟩
    intro n hn;unfold win;split_ifs <;> omega

theorem step_two (b : ℕ) (hb : 4 ≤ b) : FinitePattern 2 b := by
  apply make_finite (win 0 2) (fun n => dot 0 n + dot b n)
    (fun n => win 0 4 n + win b 4 n)
  · rfl
  · intro n; rw [pile_run,Nat.zero_add]
  · intro n; rw [pile_add,pile_dot,pile_dot]
  · intro n; exact win_bound hb
  · refine ⟨b+4,?_⟩
    intro n hn;unfold win;split_ifs <;> omega

def dozen (s n : ℕ) := dot s n + dot (s+4) n + dot (s+8) n

theorem pile_dozen (s n : ℕ) : piled 1 2 (dozen s) n = win s 12 n := by
  unfold dozen
  rw [pile_add,pile_add,pile_dot,pile_dot,pile_dot,win_join,win_join]

theorem step_three (b : ℕ) (hb : 12 ≤ b) : FinitePattern 3 b := by
  apply make_finite (fun n => win 0 3 n + win 6 3 n)
    (fun n => dozen 0 n + dozen b n) (fun n => win 0 12 n + win b 12 n)
  · rfl
  · intro n
    rw [pile_add,pile_run,pile_run,Nat.zero_add,
        show 6+b=b+6 by omega,← win_join 0 6 6,← win_join b 6 6]
    simp only [Nat.reduceAdd,Nat.zero_add]
    omega
  · intro n; rw [pile_add,pile_dozen,pile_dozen]
  · intro n; exact win_bound hb
  · refine ⟨b+12,?_⟩
    intro n hn;unfold win;split_ifs <;> omega

end QV.Exterior
