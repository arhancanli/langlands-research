import WedgeStop

noncomputable section
namespace QV.Mixed

open QV.Exterior

/-! Short obstructions for the rectangle with arbitrary centre. -/

theorem stop_2_3 : ¬ Pattern 2 3 := by
  have stop : test 2 3 3 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 3
  rw [stop] at pass
  contradiction

theorem stop_3_4 : ¬ Pattern 3 4 := by
  have stop : test 3 4 4 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 4
  rw [stop] at pass
  contradiction

theorem stop_3_8 : ¬ Pattern 3 8 := by
  have stop : test 3 8 9 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 9
  rw [stop] at pass
  contradiction

theorem stop_3_10 : ¬ Pattern 3 10 := by
  have stop : test 3 10 10 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 10
  rw [stop] at pass
  contradiction

theorem stop_close (a b : ℕ) (ha : 4 ≤ a) (hab : a < b) (hb : b < a+4) :
    ¬ Pattern a b := by
  rintro ⟨T,U,init,h⟩
  have u0 := (h 0).1
  simp [piled,earlier,init,show ¬ a ≤ 0 by omega,show ¬ b ≤ 0 by omega,
    show ¬ a+b ≤ 0 by omega] at u0
  have early (i : ℕ) (hi : i < 4) : 1 ≤ T i := by
    have v := (h i).1
    rw [piled,earlier,earlier,earlier,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),piled] at v
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [earlier] at v <;> omega
  have v := (h b).2
  have hit := early (b-a) (by omega)
  rw [piled,earlier,earlier,ite_eq_left (by omega),ite_eq_left le_rfl,Nat.sub_self] at v
  omega

end QV.Mixed
