import MixedShort
import MixedProgression
import WedgeBridge

noncomputable section
namespace QV.Mixed

open QV.Exterior

/-- The four positions are 0,a,b,a+b. No parity condition is imposed. -/
def allowed (a b : ℕ) : Prop :=
  (a=1 ∧ (b=2 ∨ 4 ≤ b)) ∨ (a=2 ∧ 4 ≤ b) ∨
  (a=3 ∧ (b=6 ∨ 12 ≤ b)) ∨ (4 ≤ a ∧ a+4 ≤ b)

theorem permits {a b : ℕ} (h : allowed a b) : FinitePattern a b := by
  rcases h with ⟨rfl,rfl|hb⟩|⟨rfl,hb⟩|⟨rfl,rfl|hb⟩|⟨ha,hb⟩
  · exact progression 1 (by decide)
  · exact step_one _ hb
  · exact QV.Exterior.step_two _ hb
  · exact progression 3 (by decide)
  · exact step_three _ hb
  · exact fourWindows _ _ ha hb

theorem necessary {a b : ℕ} (ha : 0<a) (hab : a<b) (h : Pattern a b) : allowed a b := by
  apply Classical.byContradiction
  intro w
  unfold allowed at w
  rcases (show a=1 ∨ a=2 ∨ a=3 ∨ 4 ≤ a by omega) with rfl|rfl|rfl|k
  · have : b=3 := by omega
    subst b
    exact impossible_1_3 h
  · have : b=3 := by omega
    subst b
    exact stop_2_3 h
  · rcases (show b=4 ∨ b=5 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact stop_3_4 h
    · exact impossible_3_5 h
    · exact impossible_3_7 h
    · exact stop_3_8 h
    · exact impossible_3_9 h
    · exact stop_3_10 h
    · exact impossible_3_11 h
  · exact stop_close _ _ k hab (by omega) h

theorem classification {a b : ℕ} (ha : 0<a) (hab : a<b) :
    FinitePattern a b ↔ allowed a b :=
  ⟨fun p => necessary ha hab (pattern_of_finite p),permits⟩

theorem finite_patterns {a b : ℕ} (ha : 0<a) (hab : a<b) :
    Pattern a b ↔ FinitePattern a b :=
  ⟨fun p => permits (necessary ha hab p),pattern_of_finite⟩

theorem rectangle (i j k l : ℤ) (hi : i<j) (hj : j<k) (he : i+l=j+k) :
    let a := (j-i).toNat
    let b := (k-i).toNat
    i+a=j ∧ i+b=k ∧ i+a+b=l ∧ (FinitePattern a b ↔ allowed a b) := by
  dsimp only
  exact ⟨by omega,by omega,by omega,classification (by omega) (by omega)⟩

end QV.Mixed
