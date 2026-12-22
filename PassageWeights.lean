import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
namespace QV.Passage

/-! Normalizing an arc when a positive-weight coordinate is live.
The second calculation keeps the number of positive auxiliary
variables fixed when relocating a defect. -/
variable {ι : Type*} [Fintype ι]

theorem normalize_arc (w v : ι → ℚ) (positive : ∀ i, 0 < v i)
    (live : ∃ i, 0 < w i) :
    ∃ a : ℚ, 0 < a ∧ (∀ i, 0 ≤ v i - a*w i) ∧
              (∀ i, w i ≤ 0 → 0 < v i - a*w i) ∧
              ∃ i, 0 < w i ∧ v i - a*w i = 0 := by
  classical
  let I := Finset.univ.filter (fun i => 0 < w i)
  obtain ⟨j,hj⟩ := live
  have hi : I.Nonempty := ⟨j,by simp [I,hj]⟩
  obtain ⟨m,hm,hl⟩ := Finset.exists_min_image I (fun i => v i / w i) hi
  have hw := (Finset.mem_filter.mp hm).2
  have hp := div_pos (positive m) hw
  have neg (i) (h : w i ≤ 0) : 0 < v i - (v m/w m)*w i :=
    sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp.le h) (positive i))
  refine ⟨v m / w m,hp,?_,neg,m,hw,?_⟩
  · intro i
    by_cases wi : 0 < w i
    · exact sub_nonneg.mpr ((le_div_iff₀ wi).mp (hl i (by simp [I,wi])))
    exact (neg i (le_of_not_gt wi)).le
  · rw [div_mul_cancel₀ _ (ne_of_gt hw),sub_self]

theorem same_dimension (N A lower upper J H : ℕ)
    (under : J ≤ lower) (over : A ≤ H) (fit : upper + J = lower)
    (lost : A ≤ J) (n : N = upper + H) :
    N = (lower - (J-A)) + (H-A) := by
  omega

theorem fixed_primitive_weight {p w : ℕ} (coprime : Nat.Coprime p w)
    (prime : Nat.Prime p) : ¬ p ∣ w := by
  intro d
  have c := Nat.dvd_gcd (dvd_refl p) d
  rw [coprime.gcd_eq_one] at c
  exact prime.ne_one (Nat.dvd_one.mp c)

end QV.Passage
