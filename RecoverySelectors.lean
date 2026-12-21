import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

/-! Integer rigidity of the descent tests, with a nonscalar-cube case. -/
namespace QV.Recovery
variable {a b c d A B C D t s : ℤ}

theorem gaussian_unit (h : a^2+b^2=1) :
    (a = 0 ∧ (b=1 ∨ b = -1)) ∨ (b = 0 ∧ (a=1 ∨ a = -1)) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! e <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! e <;> nlinarith [sq_nonneg a]
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl <;> revert h <;> decide

/-- Entries count the roots 1, -1, i, -i. The real and imaginary totals
come from the square multiset. Comparing determinants gives the parity. -/
theorem quartic_roots (ht : a+b=A+B) (hu : c+d=C+D)
    (hp : (b+d)%2=(B+D)%2) (h : (a-b)^2+(c-d)^2=1)
    (k : (A-B)^2+(C-D)^2=1) :
    a=A ∧ b=B ∧ c=C ∧ d=D := by
  have := gaussian_unit h
  have := gaussian_unit k
  omega

/-- For a reciprocal sixth-root list, a,b count +1,-1 and c,d
count the conjugate pairs of traces +1,-1. -/
def first (a b c d : ℤ) := a-b+c-d
def second (a b c d : ℤ) := a+b-c-d
def third (a b c d : ℤ) := a-b-2*c+2*d
def size (a b c d : ℤ) := a+b+2*c+2*d

theorem cube_congr (a b c d : ℤ) :
    first a b c d ≡ third a b c d [ZMOD 3] := by
  change (a-b+c-d)%3=(a-b-2*c+2*d)%3
  omega

theorem cost_rigid (ht : t=1 ∨ t= -1) (he : s ≡ t [ZMOD 3]) :
    0 ≤ s^2-t^2 ∧ (s^2-t^2=0 ↔ s=t) := by
  change s%3=t%3 at he
  rcases ht with rfl | rfl
  · by_cases h : s=1
    · subst s; decide
    have h1 : s ≤ -2 ∨ 2 ≤ s := by omega
    have h2 : 0 < s^2-1^2 := by rcases h1 with h1|h1 <;> nlinarith
    exact ⟨h2.le,iff_of_false h2.ne' h⟩
  · by_cases h : s= -1
    · subst s; decide
    have h1 : s ≤ -2 ∨ 2 ≤ s := by omega
    have h2 : 0 < s^2-(-1)^2 := by rcases h1 with h1|h1 <;> nlinarith
    exact ⟨h2.le,iff_of_false h2.ne' h⟩

theorem same_cubes (h : third a b c d = third A B C D)
    (ht : first A B C D = 1 ∨ first A B C D = -1) :
    0 ≤ first a b c d ^ 2 - first A B C D ^ 2 ∧
    (first a b c d ^ 2 - first A B C D ^ 2 = 0 ↔ first a b c d = first A B C D) := by
  exact cost_rigid ht ((cube_congr a b c d).trans
    (h ▸ (cube_congr A B C D).symm))

theorem sixth_recover (hn : size a b c d = size A B C D)
    (h1 : first a b c d = first A B C D)
    (h2 : second a b c d = second A B C D)
    (h3 : third a b c d = third A B C D) :
    a=A ∧ b=B ∧ c=C ∧ d=D := by
  unfold size at hn
  unfold first at h1
  unfold second at h2
  unfold third at h3
  omega

theorem sixth_collision :
    size 3 4 0 0 = size 1 2 1 1 ∧
    first 3 4 0 0 = first 1 2 1 1 ∧
    third 3 4 0 0 = third 1 2 1 1 ∧
    second 3 4 0 0 = 7 ∧ second 1 2 1 1 = 1 := by decide

theorem five_cost
    (h : (t=1 ∧ (s=5 ∨ s=1 ∨ s= -3 ∨ s=3 ∨ s= -1)) ∨
         (t= -1 ∧ (s=3 ∨ s= -1))) :
    0 ≤ (2*s-1)^2-(2*t-1)^2 ∧ ((2*s-1)^2-(2*t-1)^2=0 ↔ s=t) := by
  rcases h with ⟨rfl,rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> decide

end QV.Recovery
