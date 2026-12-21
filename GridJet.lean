import GridBox
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Consecutive partial derivatives using nested boxes.
Only ordinary derivatives of functions on a real line enter the estimate. -/
noncomputable section
open Set Function
namespace QV.Grid

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def zoom (q : ℝ) (f : ℝ → ℂ) (t : ℝ) := f (q⁻¹ * t)

theorem smooth_zoom {q : ℝ} (hq : 0 < q) {n : ℕ} {f : ℝ → ℂ} {R : ℝ}
    (hs : ContDiff ℝ (n+1) f)
    (h : ∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) f (q⁻¹ * t)‖ ≤ R) :
    LineSmooth n (zoom q f) (R / q^(n+1)) := by
  have he : ContDiff ℝ (n+1) (zoom q f) := by unfold zoom; fun_prop
  refine ⟨he.contDiffOn, ?_⟩
  intro t ht
  have hh : ContDiff ℝ (↑(n+1 : ℕ)) f := by simpa using hs
  have hh' : ContDiff ℝ (↑(n+1 : ℕ)) (zoom q f) := by simpa using he
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (width_pos n))
    hh'.contDiffAt ht]
  unfold zoom
  rw [iteratedDeriv_comp_const_smul hh q⁻¹, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h t ht) (by positivity)

theorem zoom_first {q : ℝ} (hq : 0 < q) {n : ℕ} {f : ℝ → ℂ} {v : ℂ}
    (hv : HasDerivAt f v 0) :
    ‖v‖ = q * ‖derivWithin (zoom q f) (Icc 0 (width n)) 0‖ := by
  have he : HasDerivAt (zoom q f) (q⁻¹ • v) 0 := by
    have h' : HasDerivAt f v (q⁻¹ * 0) := by simpa using hv
    exact h'.scomp (0:ℝ) (by simpa using (hasDerivAt_id' (0:ℝ)).const_mul q⁻¹)
  have h0 : (0:ℝ) ∈ Icc 0 (width n) := ⟨le_rfl, (width_pos n).le⟩
  rw [he.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (width_pos n) 0 h0),
    norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def axisLine (f : (ι → ℝ) → ℂ) (x : ι → ℝ) (i : ι) (t : ℝ) :=
  f (update x i (x i + t))

def offset (q : ℕ) (x : ι → ℝ) (i : ι) := Int.fract ((q:ℝ)*x i)

omit [DecidableEq ι] [Fintype ι] in
theorem offset_ok (q : ℕ) (x : ι → ℝ) : ∀ i, offset q x i ∈ Icc 0 1 :=
  fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- A chain from f 0 to f j. Each index is a derivative in one specified
coordinate, on the next inner box. -/
structure Chain (f : ℕ → (ι → ℝ) → ℂ) (s : ℕ → Set (ι → ℝ))
    (q n j : ℕ) (B R : ℝ) : Prop where
  grid : ∀ x ∈ s 0, ∀ z : ι → Fin (n+1),
    ‖onBox q (offset q x) x (f 0) (fun i => ((z i).val:ℝ))‖ ≤ B
  box : ∀ x ∈ s 0, LineBox n (onBox q (offset q x) x (f 0)) (R / (q:ℝ)^(n+1))
  step : ∀ l < j, ∀ x ∈ s (l+1), ∃ i : ι,
    HasDerivAt (axisLine (f l) x i) (f (l+1) x) 0 ∧
    ContDiff ℝ (n+1) (axisLine (f l) x i) ∧
    (∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) (axisLine (f l) x i) ((q:ℝ)⁻¹*t)‖ ≤ R) ∧
    ∀ a : Fin (n+1), update x i (x i + (q:ℝ)⁻¹ * (a.val:ℝ)) ∈ s l

theorem chain_bound {f : ℕ → (ι → ℝ) → ℂ} {s : ℕ → Set (ι → ℝ)}
    {q n j : ℕ} {B R : ℝ} (hq : 0 < q) (hn : 0 < n) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hc : Chain f s q n j B R) (l : ℕ) (hl : l ≤ j) (x : ι → ℝ) (hx : x ∈ s l) :
    ‖f l x‖ + R / (q:ℝ)^(n+1) ≤
    ((q:ℝ)*amplification n)^l * (amplification n ^ Fintype.card ι * (B+R / (q:ℝ)^(n+1))) := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q:ℝ) := by positivity
  have hp : 0 ≤ R / (q:ℝ)^(n+1) := by positivity
  induction l generalizing x with
  | zero =>
    rw [pow_zero, one_mul]
    exact grid_point (offset_ok _ _) hB hp (hc.box x hx) (hc.grid x hx)
  | succ l ih =>
    obtain ⟨i,hf,hs,hr,ht⟩ := hc.step l hl x hx
    let r := R / (q:ℝ)^(n+1)
    let a := ((q:ℝ)*amplification n)^l * (amplification n ^ Fintype.card ι * (B+r))
    have hb : ∀ k : Fin (n+1), ‖zoom q (axisLine (f l) x i) k‖ + r ≤ a :=
      fun k => ih (by omega) _ (ht k)
    have ha : 0 ≤ a-r :=
      sub_nonneg.mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb ⟨0, by omega⟩))
    have hline := line_first hn ha hp (smooth_zoom hqp hs hr)
        (fun k => le_sub_iff_add_le.mpr (hb k))
    change _ + r ≤ amplification n * (a-r+r) at hline
    rw [sub_add_cancel] at hline
    rw [zoom_first (n := n) hqp hf, pow_succ' ((q:ℝ) * amplification n) l, mul_assoc, mul_assoc]
    refine le_trans (add_le_add (le_refl _) (le_mul_of_one_le_left hp hq1)) ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hline hqp.le

end QV.Grid
