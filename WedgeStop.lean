import WedgePrefix

noncomputable section
namespace QV.Exterior

/-! Finite certificates for the five short obstructions. The
second number is the last position required, counting from zero. -/

theorem impossible_1_3 : ¬ Pattern 1 3 := by
  have stop : test 1 3 3 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 3
  rw [stop] at pass
  contradiction

theorem impossible_3_5 : ¬ Pattern 3 5 := by
  have stop : test 3 5 5 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 5
  rw [stop] at pass
  contradiction

theorem impossible_3_7 : ¬ Pattern 3 7 := by
  have stop : test 3 7 9 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 9
  rw [stop] at pass
  contradiction

theorem impossible_3_9 : ¬ Pattern 3 9 := by
  have stop : test 3 9 9 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 9
  rw [stop] at pass
  contradiction

theorem impossible_3_11 : ¬ Pattern 3 11 := by
  have stop : test 3 11 39 (prepend 1 fun _ => 0) (prepend 1 fun _ => 0) = false := by
    decide +kernel
  intro p
  have pass := first_pass (by decide) (by decide) p 39
  rw [stop] at pass
  contradiction

end QV.Exterior
