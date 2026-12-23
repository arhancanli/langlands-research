import TwistLift
import Mathlib.Order.Filter.Finite

noncomputable section
namespace QV.Twists

open Matrix Filter

variable {R K I J L : Type*} [CommRing R] [IsDomain R] [Fintype I]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {k : L → Type*} [∀ j, Field (k j)] {l : Filter L} [l.NeBot]

def tests [DecidableEq I] (U : J → Matrix I I R) (a : J → R) :
    Matrix (J × I) I R := Matrix.of fun ji b =>
  (U ji.1 - a ji.1 • (1 : Matrix I I R)) ji.2 b

omit [IsDomain R] in
theorem tests_row [DecidableEq I] {E : Type*} [Field E]
    (U : J → Matrix I I R) (a : J → R) (f : R →+* E) (x : I → E) (j : J) (i : I) :
    ((tests U a).map f *ᵥ x) (j,i) =
      ((U j).map f *ᵥ x) i - f (a j)*x i := by
  change (((U j - a j • (1 : Matrix I I R)).map f) *ᵥ x) i = _
  have he : (U j - a j • (1 : Matrix I I R)).map f =
      (U j).map f - (f (a j)) • (1 : Matrix I I E) := by
    ext y z
    simp [map_apply,Matrix.one_apply,apply_ite f]
  rw [he,sub_mulVec,smul_mulVec,one_mulVec]
  rfl

/-- Simultaneous specialization. Only eventual agreement for each fixed
test is needed. The system can have an infinite set of test operators. -/
theorem lift_system (U : J → Matrix I I R) (a : J → R)
    (f : ∀ j, R →+* k j) (x : ∀ j, I → k j)
    (hsep : ∀ d : R, d ≠ 0 → ∀ᶠ j in l, f j d ≠ 0)
    (hx : ∀ᶠ j in l, x j ≠ 0)
    (h : ∀ i, ∀ᶠ j in l, (U i).map (f j) *ᵥ (x j)=f j (a i) • x j) :
    ∃ v : I → K, v ≠ 0 ∧ ∀ i, (U i).map (algebraMap R K) *ᵥ v =
      algebraMap R K (a i) • v := by
  classical
  have he : ∀ s : Finset (J × I), ∀ᶠ j in l, ∃ y : I → k j, y ≠ 0 ∧
      ∀ t ∈ s, ((tests U a).map (f j) *ᵥ y) t = 0 := by
    intro s
    have h1 : ∀ᶠ j in l, ∀ t ∈ s, (U t.1).map (f j) *ᵥ (x j)=f j (a t.1) • x j :=
      (eventually_all_finset s).2 (fun t _ => h t.1)
    filter_upwards [hx,h1] with j hj hje
    refine ⟨x j,hj,?_⟩
    rintro ⟨t,b⟩ ht
    rw [tests_row]
    exact sub_eq_zero.mpr (congrFun (hje (t,b) ht) b)
  obtain ⟨v,hv,h0⟩ := all_equations (K:=K) _ _ hsep he
  refine ⟨v,hv,?_⟩
  intro i
  funext b
  have hb := congrFun h0 (i,b)
  rw [tests_row] at hb
  exact sub_eq_zero.mp hb

end QV.Twists
