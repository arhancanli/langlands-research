import GenTorsion
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Signed permutations of the coordinates x, y, -x-y. The first
three reflections transpose two coordinates, and the last three
also invert all coordinates. No torsion-freeness is assumed. -/
namespace QV.Generation
variable {A : Type*} [AddCommGroup A]

def mirror (i : Fin 6) (p : A × A) : A × A :=
  let (x,y) := p
  match i with
  | 0 => (x,-x-y)
  | 1 => (-x-y,y)
  | 2 => (y,x)
  | 3 => (-x,x+y)
  | 4 => (x+y,-y)
  | 5 => (-y,-x)

def rotation (i : Fin 6) (p : A × A) : A × A :=
  let (x,y) := p
  match i with
  | 0 => (x,y)
  | 1 => (y,-x-y)
  | 2 => (-x-y,x)
  | 3 => (-x,-y)
  | 4 => (-y,x+y)
  | 5 => (x+y,-x)

def productCode (i j : Fin 6) : Fin 6 :=
  match i, j with
  | 0, 0 => 0   | 0, 1 => 2   | 0, 2 => 1   | 0, 3 => 3   | 0, 4 => 5   | 0, 5 => 4
  | 1, 0 => 1   | 1, 1 => 0   | 1, 2 => 2   | 1, 3 => 4   | 1, 4 => 3   | 1, 5 => 5
  | 2, 0 => 2   | 2, 1 => 1   | 2, 2 => 0   | 2, 3 => 5   | 2, 4 => 4   | 2, 5 => 3
  | 3, 0 => 3   | 3, 1 => 5   | 3, 2 => 4   | 3, 3 => 0   | 3, 4 => 2   | 3, 5 => 1
  | 4, 0 => 4   | 4, 1 => 3   | 4, 2 => 5   | 4, 3 => 1   | 4, 4 => 0   | 4, 5 => 2
  | 5, 0 => 5   | 5, 1 => 4   | 5, 2 => 3   | 5, 3 => 2   | 5, 4 => 1   | 5, 5 => 0

theorem code_zero : ∀ i j, productCode i j = 0 ↔ i = j := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem mirror_product (i j : Fin 6) (p : A × A) :
    mirror i (mirror j p) = rotation (productCode i j) p := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [productCode, mirror, rotation] <;>
    (try constructor) <;> abel

theorem rotation_stabilizer {p : A × A} (hp : high p) (i : Fin 6)
    (h : rotation i p = p) : i = 0 := by
  rcases p with ⟨x,y⟩
  fin_cases i
  · rfl
  all_goals
    simp only [rotation, Prod.mk.injEq] at h
    obtain ⟨a,b⟩ := h
    exfalso
  · apply hp.2
    apply Prod.ext
    · change (3 : ℤ) • x = 0
      linear_combination (norm := module) -b - (2 : ℤ) • a
    · change (3 : ℤ) • y = 0
      linear_combination (norm := module) a - b
  · apply hp.2
    apply Prod.ext
    · change (3 : ℤ) • x = 0
      linear_combination (norm := module) b - a
    · change (3 : ℤ) • y = 0
      linear_combination (norm := module) -a - (2 : ℤ) • b
  · apply hp.1
    apply Prod.ext
    · change (2 : ℤ) • x = 0
      linear_combination (norm := module) -a
    · change (2 : ℤ) • y = 0
      linear_combination (norm := module) -b
  · have hx : x = 0 := add_right_cancel (b.trans (zero_add y).symm)
    have hy : y = 0 := neg_eq_zero.mp (a.trans hx)
    apply hp.1
    simp [hx,hy]
  · have hy : y = 0 := add_left_cancel (a.trans (add_zero x).symm)
    have hx : x = 0 := neg_eq_zero.mp (b.trans hy)
    apply hp.1
    simp [hx,hy]

theorem unique_mirror {p : A × A} (hp : high p) (i j : Fin 6)
    (hi : mirror i p = p) (hj : mirror j p = p) : i = j := by
  apply (code_zero i j).mp
  apply rotation_stabilizer hp
  rw [← mirror_product, hj, hi]

def fixedOn (D : AddSubgroup (A × A)) (i : Fin 6) : AddSubgroup D where
  carrier := {p | mirror i p.val = p.val}
  zero_mem' := by fin_cases i <;> simp [mirror]
  add_mem' := by
    intro p q hp hq
    change mirror i (p.val + q.val) = p.val + q.val
    have hadd (v w : A × A) : mirror i (v+w) = mirror i v + mirror i w := by
      rcases v with ⟨x,y⟩
      rcases w with ⟨z,t⟩
      fin_cases i <;> simp [mirror] <;> (try constructor) <;> abel
    rw [hadd, show mirror i p.val = p.val from hp, show mirror i q.val = q.val from hq]
  neg_mem' := by
    intro p hp
    change mirror i (-p.val) = -p.val
    have hneg (v : A × A) : mirror i (-v) = -mirror i v := by
      rcases v with ⟨x,y⟩
      fin_cases i <;> simp [mirror] <;> abel
    rw [hneg, show mirror i p.val = p.val from hp]

theorem high_val (D : AddSubgroup (A × A)) (p : D) :
    high p ↔ high p.val := by
  unfold high
  simp only [ne_eq, ← AddSubgroup.coe_zsmul, ← AddSubgroup.coe_zero D,
    SetLike.coe_eq_coe]

def justMirror (p : A × A) (i : Fin 6) : Prop :=
  (∀ j, rotation j p = p ↔ j = 0) ∧ (∀ j, mirror j p = p ↔ j = i)

theorem exact_high {p : A × A} (hp : high p) (i : Fin 6)
    (hi : mirror i p = p) : justMirror p i := by
  constructor
  · intro j
    exact ⟨rotation_stabilizer hp j, fun e => e.symm ▸ (show rotation 0 p = p by rfl)⟩
  · intro j
    exact ⟨fun h => unique_mirror hp _ _ h hi, fun e => e.symm ▸ hi⟩

/-- If there is a large element, all such elements have a reflection,
and no reflection fixes the subgroup, there are two different
reflection-only stabilizers. -/
theorem independent_stabilizers (D : AddSubgroup (A × A)) {p : D} (hp : high p)
    (h : ∀ u : D, high u → ∃ i, mirror i u.val = u.val)
    (k : ∀ i, fixedOn D i ≠ ⊤) :
    ∃ i j, i ≠ j ∧ justMirror p.val i ∧ ∃ t : D, justMirror t.val j := by
  obtain ⟨i,j,hij,hi,v,hv,hj⟩ := two_high_reflections (fixedOn D) hp h k
  exact ⟨i,j,hij,exact_high ((high_val D p).mp hp) _ hi,v,
    exact_high ((high_val D v).mp hv) _ hj⟩

theorem torsion_two :
    (∀ j, (∀ x y : Fin 2, rotation j (x,y) = (x,y)) ↔ (j = 0 ∨ j = 3)) ∧
    (∀ j, ¬ ∀ x y : Fin 2, mirror j (x,y) = (x,y)) ∧
    (∀ j, rotation j ((0,1) : Fin 2 × Fin 2) = (0,1) ↔ (j = 0 ∨ j = 3)) ∧
    (∀ j, mirror j ((0,1) : Fin 2 × Fin 2) = (0,1) ↔ (j = 0 ∨ j = 3)) ∧
    (∀ j, mirror j ((1,0) : Fin 2 × Fin 2) = (1,0) ↔ (j = 1 ∨ j = 4)) ∧
    (∀ j, mirror j ((1,1) : Fin 2 × Fin 2) = (1,1) ↔ (j = 2 ∨ j = 5)) := by
  decide +kernel

theorem torsion_three :
    justMirror ((0,1) : Fin 3 × Fin 3) 3 ∧
    justMirror ((1,0) : Fin 3 × Fin 3) 4 ∧
    justMirror ((1,2) : Fin 3 × Fin 3) 5 := by
  unfold justMirror
  decide +kernel

end QV.Generation
