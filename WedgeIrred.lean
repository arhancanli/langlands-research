import WedgeExpand
import WedgeGenerate

noncomputable section
namespace QV.Exterior

/-! Any submodule stable under the special linear group and
containing a nonzero alternating matrix contains the entire
second exterior power. In particular the latter is irreducible. -/

open Matrix
variable {I K : Type*} [LinearOrder I] [Fintype I] [Field K]

theorem irreducible (spare : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    {S : Submodule K (Matrix I I K)} (h : Stable S)
    {B : Matrix I I K} (b : B ∈ S) (a : alternating B) (ne : B ≠ 0)
    (C : Matrix I I K) (d : alternating C) : C ∈ S := by
  have nz : ∃ i j : I, B i j ≠ 0 := by
    by_contra bad
    apply ne
    ext i j
    exact Classical.byContradiction fun z => bad ⟨i,j,z⟩
  obtain ⟨i,j,u⟩ := nz
  obtain ⟨k,f,g⟩ := spare i j
  exact span_all (expand h f (basic_mem h b a u f g)) d

theorem four_spare (i j : Fin 4) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_cases a : i=0 ∨ j=0
  · by_cases b : i=1 ∨ j=1
    · exact ⟨2,by omega,by omega⟩
    · exact ⟨1,by omega,by omega⟩
  · exact ⟨0,by omega,by omega⟩

theorem sl4_exterior {S : Submodule K (Matrix (Fin 4) (Fin 4) K)}
    (h : Stable S) (alt : ∀ B ∈ S, alternating B) :
    S = ⊥ ∨ ∀ B, alternating B → B ∈ S := by
  by_cases trivial : ∀ B ∈ S, B = 0
  · exact Or.inl (eq_bot_iff.mpr fun B b => (Submodule.mem_bot K).mpr (trivial B b))
  · push Not at trivial
    obtain ⟨B,b,ne⟩ := trivial
    exact Or.inr (irreducible four_spare h b (alt B b) ne)

end QV.Exterior
