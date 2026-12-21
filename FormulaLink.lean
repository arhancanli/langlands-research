import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! Linkage for two systems f and u with f = H u modulo an ambient ideal.
The proof uses cancellation through mixed regular sequences. -/
namespace QV.Formula.Link
open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}

def addOne (B : Ideal R) (x : R) : Ideal R := B ⊔ Ideal.span {x}

def addVec (B : Ideal R) (v : Fin n → R) : Ideal R :=
  B ⊔ Ideal.span (Set.range v)

def regular (B : Ideal R) (x : R) : Prop :=
  ∀ a : R, a*x ∈ B → a ∈ B

/-- At step i the other equations are earlier coordinates of u
and later coordinates of f, together with the ambient ideal. -/
def mixed : {n : ℕ} → Ideal R → (Fin n → R) → (Fin n → R) → Prop
  | 0, _, _, _ => True
  | _+1, B, f, u =>
    regular (addVec B (f ∘ Fin.succ)) (f 0) ∧
    regular (addVec B (f ∘ Fin.succ)) (u 0) ∧
    mixed (addOne B (u 0)) (f ∘ Fin.succ) (u ∘ Fin.succ)

theorem mem_addOne {B : Ideal R} {x y : R} :
    y ∈ addOne B x ↔ ∃ a : R, y-a*x ∈ B := by
  rw [addOne,sup_comm,Submodule.mem_sup]
  constructor
  · rintro ⟨c,hc,d,hd,rfl⟩
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hc
    exact ⟨a,by simpa using hd⟩
  · rintro ⟨a,ha⟩
    exact ⟨a*x,Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩,_,ha,by ring⟩

theorem vec_mono (B : Ideal R) (v : Fin n → R) : B ≤ addVec B v := le_sup_left

theorem vec_entry (B : Ideal R) (v : Fin n → R) (i : Fin n) : v i ∈ addVec B v :=
  (show Ideal.span (Set.range v) ≤ addVec B v from le_sup_right) Ideal.mem_span_range_self

theorem vec_succ (B : Ideal R) (v : Fin (n+1) → R) :
    addVec B v = addOne (addVec B (v ∘ Fin.succ)) (v 0) := by
  have h : Set.range v = insert (v 0) (Set.range (v ∘ Fin.succ)) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  unfold addVec addOne
  rw [h,Ideal.span_insert]
  ac_rfl

theorem vec_one (B : Ideal R) (x : R) (v : Fin n → R) :
    addVec (addOne B x) v = addOne (addVec B v) x := by
  unfold addVec addOne
  ac_rfl

theorem matrix_into (B : Ideal R) (M : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (hx : ∀ i, x i ∈ B) (i : Fin n) :
    (M *ᵥ x) i ∈ B := by
  rw [mulVec,dotProduct]
  exact B.sum_mem (fun j _ => B.mul_mem_left (M i j) (hx j))

theorem adj_relation (B : Ideal R) (f u : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (i : Fin n) :
    (H.adjugate *ᵥ f) i - H.det * u i ∈ B := by
  have h := matrix_into B H.adjugate (f-H *ᵥ u) rel i
  rwa [mulVec_sub,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h

theorem det_in (B : Ideal R) (f u : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (i : Fin n) : H.det * u i ∈ addVec B f := by
  have h := vec_mono B f (adj_relation B f u H rel i)
  have hv := matrix_into (addVec B f) H.adjugate f (vec_entry B f) i
  simpa using (addVec B f).sub_mem hv h

theorem det_corner (B : Ideal R) (f u : Fin (n+1) → R)
    (H : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) :
    (H.submatrix Fin.succ Fin.succ).det * f 0 - H.det * u 0 ∈
      addVec B (f ∘ Fin.succ) := by
  let J := addVec B (f ∘ Fin.succ)
  have h := vec_mono B (f ∘ Fin.succ) (adj_relation B f u H rel 0)
  have hv : ∑ j : Fin n, H.adjugate 0 j.succ * f j.succ ∈ J :=
    J.sum_mem (fun i _ => J.mul_mem_left _ (vec_entry B (f ∘ Fin.succ) i))
  rw [mulVec, dotProduct, Fin.sum_univ_succ,adjugate_fin_succ_eq_det_submatrix] at h
  have := J.sub_mem h hv
  simpa [add_sub_right_comm,J] using this

theorem tail_relation (B : Ideal R) (f u : Fin (n+1) → R)
    (H : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (i : Fin n) :
    (f ∘ Fin.succ) i - (H.submatrix Fin.succ Fin.succ *ᵥ (u ∘ Fin.succ)) i ∈
      addOne B (u 0) := by
  apply mem_addOne.mpr
  refine ⟨H i.succ 0,?_⟩
  have h := rel i.succ
  rw [mulVec,dotProduct,Fin.sum_univ_succ,add_comm,← sub_sub] at h
  exact h

end QV.Formula.Link
