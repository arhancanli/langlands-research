import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Passage

/-! Blowups of corners in a toric surface.
A path means a sequence of primitive adjacent rays on which the listed
comparisons have a common sign on each closed two-dimensional sector. -/

structure Ray where
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

def mid (a b : Ray) : Ray := ⟨a.x+b.x,a.y+b.y⟩
def regular (a b : Ray) := a.x*b.y = 1+a.y*b.x

structure Test where
  u : ℤ
  v : ℤ

def Test.ev (c : Test) (a : Ray) : ℤ := c.u*a.x + c.v*a.y
def signOK (c : Test) (a b : Ray) : Prop :=
  (c.ev a ≤ 0 ∧ c.ev b ≤ 0) ∨ (0 ≤ c.ev a ∧ 0 ≤ c.ev b)

def sector (s : List Test) (a b : Ray) : Prop :=
  regular a b ∧ ∀ c ∈ s, signOK c a b

inductive Fan (s : List Test) : Ray → Ray → Prop where
  | atom (a b : Ray) : sector s a b → Fan s a b
  | cut (a b : Ray) : Fan s a (mid a b) → Fan s (mid a b) b → Fan s a b

theorem add_eval (c : Test) (a b : Ray) : c.ev (mid a b) = c.ev a + c.ev b := by
  simp only [Test.ev,mid,Nat.cast_add]
  ring

theorem divide_sector (s : List Test) (a b : Ray) (h : sector s a b) :
    sector s a (mid a b) ∧ sector s (mid a b) b := by
  obtain ⟨r,H⟩ := h
  have adj : regular a (mid a b) ∧ regular (mid a b) b := by
    simp only [regular,mid, Nat.mul_add,Nat.add_mul] at r ⊢
    rw [Nat.mul_comm a.y a.x,Nat.mul_comm b.y b.x]
    omega
  constructor
  · refine ⟨adj.1,fun c hc => ?_⟩
    have l := H c hc
    unfold signOK at *
    rw [add_eval]
    omega
  · refine ⟨adj.2,fun c hc => ?_⟩
    have l := H c hc
    unfold signOK at *
    rw [add_eval]
    omega

def gap (c : Test) (a b : Ray) : ℕ := (c.ev a).natAbs + (c.ev b).natAbs

theorem insert_test (s : List Test) (c : Test) (a b : Ray) (h : sector s a b) :
    Fan (c :: s) a b := by
  by_cases good : signOK c a b
  · apply Fan.atom
    exact ⟨h.1,fun t ht => by
      rcases List.mem_cons.mp ht with rfl|hm
      · exact good
      · exact h.2 t hm⟩
  obtain ⟨l,r⟩ := divide_sector s a b h
  apply Fan.cut
  · by_cases left : signOK c a (mid a b)
    · apply Fan.atom
      exact ⟨l.1,fun t ht => by
        rcases List.mem_cons.mp ht with rfl|hm
        · exact left
        · exact l.2 t hm⟩
    exact insert_test s c a (mid a b) l
  · by_cases right : signOK c (mid a b) b
    · apply Fan.atom
      exact ⟨r.1,fun t ht => by
        rcases List.mem_cons.mp ht with rfl|hm
        · exact right
        · exact r.2 t hm⟩
    exact insert_test s c (mid a b) b r
termination_by gap c a b
decreasing_by
  all_goals
    simp only [gap,signOK,add_eval] at *
    omega

theorem refine_fan {s : List Test} {a b : Ray} (h : Fan s a b) (c : Test) :
    Fan (c :: s) a b := by
  induction h with
  | atom u v d => exact insert_test _ _ _ _ d
  | cut u v _ _ l r => exact Fan.cut u v l r

theorem resolve (s : List Test) : Fan s ⟨1,0⟩ ⟨0,1⟩ := by
  induction s with
  | nil => exact Fan.atom _ _ ⟨by simp [regular],by simp⟩
  | cons c s ih => exact refine_fan ih c

end QV.Passage
