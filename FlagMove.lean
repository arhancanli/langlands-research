import FlagRise

/-! At stage p the A-strand keeps its grades. All later B-strand
coordinates have the current grade p. Moving them to p+1 interchanges
a column with a rectangular block, with a common kernel. -/
noncomputable section
open Matrix Finset
namespace QV.Flags

structure Slot where
  short : Bool
  pos : ℕ
deriving DecidableEq

def stage (p : ℕ) (x : Slot) : ℕ := if x.short then min x.pos p else x.pos
def moving (p : ℕ) (x : Slot) : Prop := x.short = true ∧ p < x.pos
def anchor (p : ℕ) (x : Slot) : Prop := x.short = false ∧ x.pos = p
def inPair (p : ℕ) (x : Slot) : Prop := x.pos = p

def edge (p : ℕ) (x y : Slot) : Prop :=
  x.short = y.short ∧ y.pos = x.pos + 1 ∧ (x.short = false ∨ y.pos ≤ p)

theorem common_kernel (p : ℕ) (x y : Slot) :
    (stage p x < stage p y ∧ ¬ (moving p x ∧ anchor (p+1) y)) ↔
    (stage (p+1) x < stage (p+1) y ∧ ¬ (inPair p x ∧ moving p y)) := by
  rcases x with ⟨_ | _,i⟩ <;> rcases y with ⟨_ | _,j⟩ <;>
    simp [stage,moving,anchor,inPair] <;> omega

theorem edge_adjacent {p : ℕ} {x y : Slot} (h : edge p x y) :
    stage p y = stage p x + 1 := by
  rcases x with ⟨_ | _,i⟩ <;> rcases y with ⟨_ | _,j⟩ <;>
    simp [stage,edge] at * <;> omega

theorem new_edge {p : ℕ} {x y : Slot} (h : edge (p+1) x y) (hold : ¬edge p x y) :
    inPair p x ∧ moving p y := by
  rcases x with ⟨_ | _,i⟩ <;> rcases y with ⟨_ | _,j⟩ <;>
    simp [inPair,moving,edge] at * <;> omega

theorem edge_unchanged {p : ℕ} {x y : Slot} (h : edge p x y) :
    ¬ moving p y ∧ (anchor p x → anchor (p+1) y) := by
  rcases x with ⟨_ | _,i⟩ <;> rcases y with ⟨_ | _,j⟩ <;>
    simp [anchor,moving,edge] at * <;> omega

variable {I R : Type*} [CommRing R] (v : I → Slot)

def shear (p : ℕ) (M : Matrix I I R) : Prop :=
  ∀ a b, M a b ≠ 0 → anchor p (v a) ∧ moving p (v b)

def allowed (p : ℕ) (T : Matrix I I R) := raises (stage p ∘ v) (stage p ∘ v) T

theorem row_col_kernel (p : ℕ) (T : Matrix I I R) :
    (allowed v p T ∧ ∀ a b, moving p (v a) → anchor (p+1) (v b) → T a b = 0) ↔
    (allowed v (p+1) T ∧ ∀ a b, inPair p (v a) → moving p (v b) → T a b = 0) := by
  constructor
  · rintro ⟨ha,hb⟩
    have step (a b : I) (h : T a b ≠ 0) := (common_kernel p (v a) (v b)).mp
      ⟨lt_of_not_ge (fun h' => h (ha a b h')),fun e => h (hb a b e.1 e.2)⟩
    exact ⟨fun a b h => by_contra fun hn => (step a b hn).1.not_ge h,
      fun a b e f => by_contra fun hn => (step a b hn).2 ⟨e,f⟩⟩
  · rintro ⟨ha,hb⟩
    have step (a b : I) (h : T a b ≠ 0) := (common_kernel p (v a) (v b)).mpr
      ⟨lt_of_not_ge (fun h' => h (ha a b h')),fun e => h (hb a b e.1 e.2)⟩
    exact ⟨fun a b h => by_contra fun hn => (step a b hn).1.not_ge h,
      fun a b e f => by_contra fun hn => (step a b hn).2 ⟨e,f⟩⟩

variable [Fintype I] {v} {p : ℕ} {M T : Matrix I I R}

omit [Fintype I] in
theorem shear_entries (h : shear v p M) {a b : I} (h₀ : M a b ≠ 0) :
    stage p (v a) = p ∧ stage p (v b) = p ∧ (v a).short ≠ (v b).short := by
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩⟩ := h a b h₀
  simp [stage,a1,a2,b1,min_eq_right b2.le]

theorem shear_square (h : shear v p M) : M * M = 0 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro c _
  by_cases h1 : M a c = 0
  · rw [h1,zero_mul]
  have hc := (h a c h1).2.1
  have h2 : M c b = 0 := by
    by_contra hn
    exact Bool.false_ne_true ((h c b hn).1.1.symm.trans hc)
  rw [h2,mul_zero]

theorem shear_left (h : shear v p M) (ht : allowed v p T) : allowed v p (M*T) := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro c _
  by_cases h1 : M a c = 0
  · rw [h1,zero_mul]
  obtain ⟨ha,hc,_⟩ := shear_entries h h1
  rw [ht c b (by simp only [Function.comp_apply] at *; omega),mul_zero]

theorem shear_right (h : shear v p M) (ht : allowed v p T) : allowed v p (T*M) := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro c _
  by_cases h1 : M c b = 0
  · rw [h1,mul_zero]
  obtain ⟨hc,hb,_⟩ := shear_entries h h1
  rw [ht a c (by simp only [Function.comp_apply] at *; omega),zero_mul]

end QV.Flags
