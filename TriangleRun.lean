import TriangleBoundary

noncomputable section
namespace QV.Triangle

/-! Count all bottom-row tiles on a prefix at stride a. The
next position is occupied and no bottom row crosses it. The
two flags reserve endpoints for blocks at either end. -/

variable {a b m L : ℕ} {T : Starts} {S : Region}

def clean (a m : ℕ) (T : Starts) (y n : ℕ) : Prop :=
  ∀ r < n, ∃ o u i, T o u ∧ cell m o i 0 ∧ u+i*a = y+r*a

def edge (a m : ℕ) (T : Starts) (v : ℕ) : Prop :=
  ∀ {o u i}, T o u → cell m o i 0 → u+i*a=v → i=0

theorem clean_prefix {y n k : ℕ} (h : clean a m T y n) (hk : k ≤ n) :
    clean a m T y k :=
  fun r hr => h r (Nat.lt_of_lt_of_le hr hk)

theorem run (h : Layout a b m T S) (hm : 1 ≤ m)
    (y : ℕ) (hy : y < a) (f : ℕ) (hf : f ≤ 1) (front : f = 1 → T true y)
    (n e : ℕ) (he : e ≤ 1) (nil : n=0 → f+e≤1)
    (span : clean a m T y n) (stop : edge a m T (y+n*a))
    (last : ∀ j, j+1=n → e=1 → ¬ T false (y+j*a)) :
    ∃ s t, n=s*(m+1)+t ∧ t+f+e ≤ s+1 := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,0,by simp,by have := nil rfl;omega⟩
    | succ n =>
      obtain ⟨o,u,i,t,c,z⟩ := span n (by omega)
      cases o
      · simp [cell] at c
        subst i
        simp at z
        subst u
        have e0 : e = 0 := by
          by_contra hh
          exact last n rfl (by omega) t
        have prev : edge a m T (y+n*a) := by
          intro p x j tx cx eq
          exact boundary_of_start h t tx cx eq
        have small : n=0 → f+1 ≤ 1 := by
          intro hn
          subst n
          simp at t
          by_contra hh
          exact opposite h y (front (by omega)) t
        have sep : ∀ j, j+1=n → (1:ℕ)=1 → ¬ T false (y+j*a) := by
          intro j hj _ v
          exact not_next h hm v t (by rw [← hj,Nat.succ_mul];omega)
        obtain ⟨p,q,x,w⟩ := ih n (by omega) 1 le_rfl small
          (clean_prefix span (by omega)) prev sep
        exact ⟨p,q+1,by omega,by omega⟩
      · have im : i=m := by
          have hi : i ≤ m := c.2
          by_contra ne
          have more : cell m true (i+1) 0 := ⟨by omega,by omega⟩
          have hit := stop t more (by rw [Nat.succ_mul, Nat.succ_mul n];omega)
          omega
        subst i
        have mn : m ≤ n := by
          by_contra bad
          have q := Nat.mul_le_mul_right a (show n+1 ≤ m by omega)
          rw [Nat.succ_mul] at q
          omega
        have zu : u = y+(n-m)*a := by
          have eq := Nat.add_mul (n-m) m a
          rw [Nat.sub_add_cancel mn] at eq
          omega
        have prev : edge a m T (y+(n-m)*a) := by
          rw [← zu]
          intro p x j tx cx eq
          exact boundary_of_start h t tx cx eq
        obtain ⟨p,q,x,w⟩ := ih (n-m) (by omega) 0 (by omega) (by omega)
          (clean_prefix span (by omega)) prev (by intro j _ e1;omega)
        exact ⟨p+1,q,by rw [Nat.succ_mul p];omega,by omega⟩

end QV.Triangle
