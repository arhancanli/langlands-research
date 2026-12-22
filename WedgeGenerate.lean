import WedgeMove

noncomputable section
namespace QV.Exterior

/-! Two elementary differences recover a scalar multiple of a
basic alternating matrix from any nonzero off-diagonal entry.
Replacing one endpoint then generates all the basic matrices. -/

open Matrix
variable {I K : Type*} [DecidableEq I] [Fintype I] [Field K]
    {S : Submodule K (Matrix I I K)}

theorem extract (i j k l : I) (ne : j ≠ k) {B : Matrix I I K} (a : alternating B) :
    step l j (step k i B) = B i j • blade k l := by
  ext x y
  rw [step_entry _ _ _ _ (step_alt k i a),step_entry _ _ _ _ a,step_entry _ _ _ _ a,
      Matrix.smul_apply,blade_entry]
  simp only [ne,↓reduceIte,zero_sub,smul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,
    @eq_comm _ k x,@eq_comm _ l y,@eq_comm _ l x,@eq_comm _ k y,ite_and]
  split_ifs <;> simp

theorem change_tip {i j : I} (ne : i ≠ j) (l : I) :
    step l j (blade i j : Matrix I I K) = blade i l := by
  ext x y
  rw [step_entry _ _ _ _ (blade_alt i j),blade_entry,blade_entry,blade_entry]
  simp only [ne,false_and,true_and,↓reduceIte,zero_sub,@eq_comm _ l x,@eq_comm _ l y,ite_and]
  split_ifs <;> simp

omit [Fintype I] in
theorem reverse_mem {i j : I} (b : blade i j ∈ S) : blade j i ∈ S := by
  rw [blade_flip];exact S.neg_mem b

theorem tip_mem (h : Stable S) {i j : I} (ne : i ≠ j) (b : blade i j ∈ S) (l : I) :
    blade i l ∈ S := by
  by_cases e : l=j
  · exact e ▸ b
  · rw [← change_tip ne]; exact step_mem h b e

theorem expand (h : Stable S) {i j : I} (ne : i ≠ j) (b : blade i j ∈ S)
    (x y : I) : blade x y ∈ S := by
  by_cases e : x=i
  · subst x; exact tip_mem h ne b y
  · exact tip_mem h e (reverse_mem (tip_mem h ne b x)) y

theorem basic_mem (h : Stable S) {B : Matrix I I K} (b : B ∈ S) (a : alternating B)
    {i j k : I} (u : B i j ≠ 0) (f : k ≠ i) (g : k ≠ j) :
    blade k i ∈ S := by
  have ne : i ≠ j := by intro e; subst j;exact u (a.1 i)
  have m := step_mem h (step_mem h b f) ne
  rw [extract i j k i g.symm a] at m
  simpa [smul_smul,u] using S.smul_mem (B i j)⁻¹ m

end QV.Exterior
