import WedgeStop
import WedgeBridge
import WedgeMiddle

noncomputable section
namespace QV.Exterior

/-! Write the centered quartet as -u,-v,v,u with u>v>0.
The two steps of the translated rectangle are a=u-v and
b=u+v. Here both sides of a common pattern are disjoint. -/

def exception (u v : ℕ) : Prop :=
  (v=1 ∧ u≠3) ∨ (u=v+3 ∧ 2≤v ∧ v≤4)

theorem forced_exception {u v : ℕ} (hv : 0<v) (hu : v<u) (e : exception u v) :
    ¬ Pattern (u-v) (u+v) := by
  rcases e with ⟨rfl,ne⟩|⟨rfl,l,r⟩
  · rcases (show u=2 ∨ u=4 ∨ 5≤u by omega) with rfl|rfl|h
    · exact impossible_1_3
    · exact impossible_3_5
    · rw [show u+1=u-1+2 by omega]
      exact no_inner_two (u-1) (by omega)
  · rcases (show v=2 ∨ v=3 ∨ v=4 by omega) with rfl|rfl|rfl
    · exact impossible_3_7
    · exact impossible_3_9
    · exact impossible_3_11

theorem construct {u v : ℕ} (hv : 0<v) (hu : v<u) (e : ¬ exception u v) :
    FinitePattern (u-v) (u+v) := by
  unfold exception at e
  rcases (show u-v=1 ∨ u-v=2 ∨ u-v=3 ∨ 4≤u-v by omega) with h|h|h|h
  · rw [h];exact step_one _ (by omega)
  · rw [h];exact step_two _ (by omega)
  · rw [h];exact step_three _ (by omega)
  · exact fourWindows _ _ h (by omega)

theorem block_classification (u v : ℕ) (hv : 0<v) (hu : v<u) :
    FinitePattern (u-v) (u+v) ↔ ¬ exception u v :=
  ⟨fun p e => forced_exception hv hu e (pattern_of_finite p),construct hv hu⟩

theorem finite_if_infinite (u v : ℕ) (hv : 0<v) (hu : v<u) :
    Pattern (u-v) (u+v) ↔ FinitePattern (u-v) (u+v) := by
  refine ⟨fun p => ?_,pattern_of_finite⟩
  exact construct hv hu (fun e => forced_exception hv hu e p)

end QV.Exterior
