import GridLine
import GridLimit

/-! A grid estimate obtained by one-variable Taylor inequalities only. -/
noncomputable section
open Set Function Filter Topology
namespace QV.Grid

variable {ι : Type*} [DecidableEq ι]

def LineBox (n : ℕ) (f : (ι → ℝ) → ℂ) (R : ℝ) :=
  ∀ (i : ι) (x : ι → ℝ), (∀ r, x r ∈ Icc 0 (width n)) →
     LineSmooth n (fun u => f (update x i u)) R

def partialBox (n : ℕ) (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i, if i ∈ s then x i ∈ Icc 0 1 else ∃ j : Fin (n+1), x i = (j.val:ℝ)

theorem partial_range {x : ι → ℝ} {s : Finset ι} {n : ℕ}
    (hx : partialBox n s x) (i : ι) : x i ∈ Icc 0 (width n) := by
  have h := hx i
  split at h
  · exact ⟨h.1, h.2.trans (by simp [width])⟩
  · obtain ⟨j,he⟩ := h
    rw [he]
    exact ⟨by positivity, by unfold width; exact_mod_cast j.isLt.le⟩

theorem partial_bound {n : ℕ} {B R : ℝ} (_hB : 0 ≤ B) (hR : 0 ≤ R)
    {f : (ι → ℝ) → ℂ} (hf : LineBox n f R)
    (hb : ∀ z : ι → Fin (n+1), ‖f (fun i => ((z i).val:ℝ))‖ ≤ B)
    (s : Finset ι) : ∀ x, partialBox n s x →
    ‖f x‖ + R ≤ amplification n ^ s.card * (B+R) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [partialBox, Finset.notMem_empty, ite_false] at hx
    choose z hz using hx
    rw [funext hz, Finset.card_empty, pow_zero, one_mul]
    exact add_le_add_left (hb z) _
  | @insert i s hi ih =>
    intro x hx
    have hxi := hx i
    rw [ite_eq_left (Finset.mem_insert_self i s)] at hxi
    let a := amplification n ^ s.card * (B+R)
    have hh : ∀ j : Fin (n+1), ‖f (update x i (j.val:ℝ))‖ + R ≤ a := by
      intro j
      apply ih
      intro k
      by_cases hk : k = i
      · subst k
        rw [ite_eq_right hi, update_self]
        exact ⟨j,rfl⟩
      · have he := hx k
        simpa only [Finset.mem_insert, hk, false_or, update_of_ne hk] using he
    have h0 : 0 ≤ a-R := by
      have hl := hh ⟨0, by omega⟩
      exact sub_nonneg.mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans hl)
    have he := line_value h0 hR (hf i x (partial_range hx))
       (fun j => le_sub_iff_add_le.mpr (hh j)) hxi
    rw [update_eq_self, sub_add_cancel] at he
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact he

variable [Fintype ι]

theorem box_bound {n : ℕ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    {f : (ι → ℝ) → ℂ} (hf : LineBox n f R)
    (hb : ∀ z : ι → Fin (n+1), ‖f (fun i => ((z i).val:ℝ))‖ ≤ B)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc 0 1) :
    ‖f x‖ + R ≤ amplification n ^ Fintype.card ι * (B+R) := by
  exact partial_bound hB hR hf hb Finset.univ x (by simpa [partialBox] using hx)

/-- A grid centered at the point x, with integer node coordinates.
r is its denominator, so the input array sees the smooth function on
a box of side (L+1)/r. The target point is at fractional offset u. -/
def onBox (r : ℝ) (u x : ι → ℝ) (f : (ι → ℝ) → ℂ) (v : ι → ℝ) :=
  f (fun i => x i + (v i - u i)/r)

theorem grid_point {n : ℕ} {r : ℝ} {u x : ι → ℝ} (hu : ∀ i, u i ∈ Icc 0 1)
    {f : (ι → ℝ) → ℂ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hf : LineBox n (onBox r u x f) R)
    (hb : ∀ z : ι → Fin (n+1), ‖onBox r u x f (fun i => ((z i).val:ℝ))‖ ≤ B) :
    ‖f x‖ + R ≤ amplification n ^ Fintype.card ι * (B+R) := by
  simpa [onBox] using box_bound hB hR hf hb hu

omit [DecidableEq ι] [Fintype ι] in
theorem grid_sample {n : ℕ} {q : ℕ} (hq : 0 < q) (x : ι → ℝ) (z : ι → Fin (n+1)) :
    ∃ a : ι → ℤ, (fun i => x i + (((z i).val : ℝ) - Int.fract (q * x i))/q) =
      fun i => (a i : ℝ) / q := by
  refine ⟨fun i => ⌊(q:ℝ) * x i⌋ + ((z i).val : ℤ), ?_⟩
  funext i
  rw [Int.fract]
  push_cast
  field_simp
  ring

end QV.Grid
