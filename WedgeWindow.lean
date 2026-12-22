import WedgePattern

noncomputable section
namespace QV.Exterior

/-! Runs of consecutive integers in finite common patterns. -/

def win (s w n : ℕ) : ℕ := if s ≤ n ∧ n < s+w then 1 else 0

def dot (s : ℕ) : ℕ → ℕ := win s 1

theorem win_join (s u v n : ℕ) :
    win s u n + win (s+u) v n = win s (u+v) n := by
  unfold win
  split_ifs <;> omega

theorem win_bound {s u r v n : ℕ} (h : s+u ≤ r) :
    win s u n + win r v n ≤ 1 := by
  unfold win
  split_ifs <;> omega

theorem win_shift (s u n i : ℕ) : earlier (win s u) n i = win (s+i) u n := by
  unfold earlier win
  split_ifs <;> omega

theorem win_piled (a b s u n : ℕ) :
    piled a b (win s u) n =
      win s u n + win (s+a) u n + win (s+b) u n + win (s+a+b) u n := by
  simp only [piled,win_shift,Nat.add_assoc]

theorem pile_add (a b : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    piled a b (fun t => f t + g t) n = piled a b f n + piled a b g n := by
  have aux (i) : earlier (fun t => f t + g t) n i = earlier f n i + earlier g n i := by
    unfold earlier
    split <;> simp
  simp only [piled,aux]
  omega

theorem pile_run (a b s n : ℕ) :
    piled a b (win s a) n = win s (a+a) n + win (s+b) (a+a) n := by
  rw [win_piled,← win_join,← win_join (s+b),show s+b+a=s+a+b by omega]
  omega

theorem pile_dot (s n : ℕ) : piled 1 2 (dot s) n = win s 4 n := by
  unfold dot
  rw [pile_run]
  exact win_join s 2 2 n

theorem make_finite {a b : ℕ} (T U : ℕ → ℕ) (O : ℕ → ℕ) (init : T 0=1)
    (left : ∀ n, piled a b T n = O n) (right : ∀ n, piled 1 2 U n = O n)
    (one : ∀ n, O n ≤ 1) (fin : ∃ L, ∀ n, L ≤ n → O n = 0) :
    FinitePattern a b := by
  obtain ⟨L,hl⟩ := fin
  refine ⟨T,U,init,fun n => ?_,L,fun n hn => ?_⟩
  · rw [left,right];exact ⟨rfl,one n⟩
  · have l := (left n).trans (hl n hn)
    have r := (right n).trans (hl n hn)
    unfold piled at l r
    omega

end QV.Exterior
