import WedgePattern

noncomputable section
namespace QV.Exterior

/-! If the inner gap is two and the outer gaps at least four,
the first three forced starts alone cause an overlap. -/

theorem no_inner_two (a : ℕ) (ha : 4 ≤ a) : ¬ Pattern a (a+2) := by
  rintro ⟨T,U,init,h⟩
  have v0 := h 0
  have v2 := h 2
  have v := (h (a+2)).2
  simp [piled,earlier,show ¬ a ≤ 0 by omega,show ¬ a ≤ 2 by omega,
    show ¬ a+2 ≤ 2 by omega,show ¬ a+(a+2) ≤ 2 by omega] at v0 v2
  rw [piled,earlier,earlier,ite_eq_left (by omega),ite_eq_left (by omega),
      Nat.sub_self,show a+2-a=2 by omega] at v
  omega

end QV.Exterior
