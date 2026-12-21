import FlagMove

/-! Whole-block conjugation with the incoming and outgoing characters.
The incoming correction term -T*M is kept explicitly. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace QV.Flags

variable {I R : Type*} [CommRing R] [Fintype I] {p : ℕ}
    {v : I → Slot} {M T : Matrix I I R}

def moved (M T : Matrix I I R) := T + M * T - T * M

theorem stable (h : shear v p M) (ht : allowed v p T) : allowed v p (moved M T) :=
  raises_sub (raises_add ht (shear_left h ht)) (shear_right h ht)

theorem triple_zero (h : shear v p M) (ht : allowed v p T) : M*T*M = 0 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro c _
  by_cases hn : M c b = 0
  · rw [hn,mul_zero]
  obtain ⟨hc,_,_⟩ := shear_entries h hn
  rw [Matrix.mul_apply,sum_mul]
  apply sum_eq_zero
  intro d _
  by_cases he : M a d = 0
  · rw [he,zero_mul,zero_mul]
  obtain ⟨_,hd,_⟩ := shear_entries h he
  rw [ht d c (by simp [hc,hd]),mul_zero,zero_mul]

theorem conjugate [DecidableEq I] (h : shear v p M) (ht : allowed v p T) :
    (1+M) * (1+T) * (1-M) = 1 + moved M T := by
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    shear_square h,triple_zero h ht, moved]
  abel

theorem shear_inverse [DecidableEq I] (h : shear v p M) :
    (1+M) * (1-M) = 1 ∧ (1-M) * (1+M) = 1 := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,shear_square h]
  constructor <;> abel

theorem corrected_edge (h : shear v p M) (a b : I) (he : edge p (v a) (v b)) :
    moved M T a b = T a b + if anchor p (v a) then
      ∑ j, M a j * T j b else 0 := by
  have hz : (T*M) a b = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    have hn : M j b = 0 := by
      by_contra hh
      exact (edge_unchanged he).1 (h j b hh).2
    rw [hn,mul_zero]
  rw [moved,Matrix.sub_apply,Matrix.add_apply,hz,sub_zero,Matrix.mul_apply]
  split_ifs with hn
  · rfl
  · congr 1
    apply sum_eq_zero
    intro j _
    have hh : M a j = 0 := by
      by_contra hh
      exact hn (h a j hh).1
    rw [hh,zero_mul]

def phase (v : I → Slot) (p : ℕ) (w T : Matrix I I R) :=
  ∑ a, ∑ b, if edge p (v a) (v b) then w a b * T a b else 0

theorem phase_move (h : shear v p M) (w : Matrix I I R) :
    phase v p w (moved M T) = phase v p w T +
      ∑ a, ∑ b, if edge p (v a) (v b) ∧ anchor p (v a)
        then w a b * ∑ j, M a j * T j b else 0 := by
  unfold phase
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases he : edge p (v a) (v b)
  · rw [ite_eq_left he,corrected_edge h a b he]
    by_cases ha : anchor p (v a) <;> simp [he,ha,mul_add]
  · simp [he]

theorem phase_common (w : Matrix I I R)
    (hd : ∀ a b, inPair p (v a) → moving p (v b) → T a b = 0) :
    phase v (p+1) w T = phase v p w T := by
  unfold phase
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases ho : edge p (v a) (v b)
  · have he : edge (p+1) (v a) (v b) := by
      refine ⟨ho.1, ho.2.1, ho.2.2.imp_right fun hi => ?_⟩
      exact Nat.le_succ_of_le hi
    rw [ite_eq_left he, ite_eq_left ho]
  · by_cases he : edge (p+1) (v a) (v b)
    · obtain ⟨ha,hb⟩ := new_edge he ho
      simp [hd a b ha hb]
    · simp [ho,he]

end QV.Flags
