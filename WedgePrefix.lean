import WedgePattern

noncomputable section
namespace QV.Exterior

/-! Decide whether two partial patterns can be extended for a
specified number of positions. Each transition uses the number
of previous hits on the two sides, so there are at most two
possibilities. Only the double vacancy can allow both choices. -/

def prior (T : ℕ → ℕ) (n i : ℕ) := earlier T n (i+1)

def prepend (x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => f i

theorem prior_zero (T : ℕ → ℕ) : prior T 0 = fun _ => 0 := by
  funext i; simp [prior,earlier]

theorem prior_succ (T : ℕ → ℕ) (n : ℕ) :
    prior T (n+1) = prepend (T n) (prior T n) := by
  funext i
  cases i
  · simp [prior,earlier,prepend]
  · simp [prior,earlier,prepend]

def test (a b : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool
  | 0,_,_ => true
  | k+1,t,u =>
    let l := t (a-1) + t (b-1) + t (a+b-1)
    let r := u 0 + u 1 + u 2
    (l == 0 && r == 0 && test a b k (prepend 0 t) (prepend 0 u)) ||
    (decide (l ≤ 1) && decide (r ≤ 1) &&
      test a b k (prepend (1-l) t) (prepend (1-r) u))

theorem test_pass {a b : ℕ} (ha : 0<a) (hb : 0<b) (T U : ℕ → ℕ)
    (h : ∀ n, piled a b T n = piled 1 2 U n ∧ piled a b T n ≤ 1) (k n : ℕ) :
    test a b k (prior T n) (prior U n) = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have w := ih (n+1)
    rw [prior_succ,prior_succ] at w
    have v := h n
    have reduce (s : ℕ) (hs : 0<s) : earlier T n s = prior T n (s-1) := by
      rw [prior,Nat.sub_add_cancel hs]
    simp only [piled,reduce a ha,reduce b hb,reduce (a+b) (by omega)] at v
    let l := prior T n (a-1)+prior T n (b-1)+prior T n (a+b-1)
    let r := prior U n 0+prior U n 1+prior U n 2
    have bal : T n + l = U n + r ∧ T n + l ≤ 1 := by
      simp only [l,r,prior,Nat.reduceAdd] at v ⊢
      omega
    rw [test]
    change ((l == 0 && r == 0 && _) || (decide (l ≤ 1) && decide (r ≤ 1) && _)) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    by_cases z : T n + l = 0
    · left
      rw [show T n=0 by omega,show U n=0 by omega] at w
      exact ⟨⟨by omega,by omega⟩,w⟩
    · right
      rw [show T n=1-l by omega,show U n=1-r by omega] at w
      exact ⟨⟨by omega,by omega⟩,w⟩

theorem first_pass {a b : ℕ} (ha : 0<a) (hb : 0<b) (d : Pattern a b) (k : ℕ) :
    test a b k (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = true := by
  obtain ⟨T,U,t,h⟩ := d
  have z := (h 0).1
  have u : U 0 = 1 := by
    simp [piled,earlier,t,show ¬ a ≤ 0 by omega,show ¬ b ≤ 0 by omega,
      show ¬ a+b ≤ 0 by omega] at z
    omega
  have f := test_pass ha hb T U h k (0+1)
  rwa [prior_succ,prior_succ,prior_zero,prior_zero,t,u] at f

end QV.Exterior
