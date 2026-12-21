import GridJet

/-! Dyadic convergence from ordinary integer grid samples and one-dimensional
bounds on the original functions. -/
noncomputable section
open Set Function Filter Topology
namespace QV.Grid

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
theorem line_identity (q : ℝ) (x u z : ι → ℝ) (i : ι) (f : (ι → ℝ) → ℂ) :
    (fun t => onBox q u x f (update z i t)) =
      zoom q (axisLine f (fun j => x j + (update z i 0 j - u j) / q) i) := by
  funext t
  unfold onBox zoom axisLine
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [update_self]
    ring
  · simp [update_of_ne hj]

omit [Fintype ι] [DecidableEq ι] in
theorem box_offset {n q : ℕ} (hq : 0 < q) (x : ι → ℝ) {z : ι → ℝ}
    (hz : ∀ i, z i ∈ Icc 0 (width n)) (i : ι) :
    |(x i + (z i - offset q x i)/q) - x i| ≤ width n / q := by
  rw [add_sub_cancel_left, abs_div, abs_of_pos (show 0 < (q:ℝ) by positivity)]
  have hu := offset_ok q x i
  have hw : 1 ≤ width n := by unfold width; simp
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [(hz i).1, hu.2], by linarith [(hz i).2, hu.1]⟩) (by positivity)

/-- The unscaled input needed on a neighborhood of the outer box. -/
def Raw (f : (ι → ℝ) → ℂ) (s : Set (ι → ℝ)) (q n : ℕ) (B R : ℝ) :=
  ∀ x ∈ s, ∀ v : ι → ℝ, (∀ i, |v i - x i| ≤ width n / q) →
    ((∃ a : ι → ℤ, v = fun i => (a i : ℝ)/q) → ‖f v‖ ≤ B) ∧
    ∀ i : ι, ContDiff ℝ (n+1) (axisLine f v i) ∧
      ∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) (axisLine f v i) ((q:ℝ)⁻¹ * t)‖ ≤ R

omit [Fintype ι] in
theorem raw_grid {f : (ι → ℝ) → ℂ} {s : Set (ι → ℝ)} {q n : ℕ} {B R : ℝ}
    (hq : 0 < q) (hf : Raw f s q n B R) (x : ι → ℝ) (hx : x ∈ s) (z : ι → Fin (n+1)) :
    ‖onBox q (offset q x) x f (fun i => ((z i).val:ℝ))‖ ≤ B := by
  have hz : ∀ i, ((z i).val:ℝ) ∈ Icc 0 (width n) := fun i => by
    refine ⟨by positivity, ?_⟩
    unfold width
    exact_mod_cast (z i).isLt.le
  exact (hf x hx _ (box_offset hq x hz)).1 (grid_sample hq x z)

omit [Fintype ι] in
theorem raw_box {f : (ι → ℝ) → ℂ} {s : Set (ι → ℝ)} {q n : ℕ} {B R : ℝ}
    (hq : 0 < q) (hf : Raw f s q n B R) (x : ι → ℝ) (hx : x ∈ s) :
    LineBox n (onBox q (offset q x) x f) (R/(q:ℝ)^(n+1)) := by
  intro i z hz
  have hv : ∀ j, update z i 0 j ∈ Icc 0 (width n) := by
    intro j
    by_cases h : j = i
    · subst j
      rw [update_self]
      exact ⟨le_rfl, (width_pos n).le⟩
    · simpa [update_of_ne h] using hz j
  rw [line_identity]
  obtain ⟨hs,ht⟩ := (hf x hx _ (box_offset hq x hv)).2 i
  exact smooth_zoom (by positivity) hs ht

def derivativeBox (f : ℕ → (ι → ℝ) → ℂ) (s : ℕ → Set (ι → ℝ))
    (q n j : ℕ) (B R : ℝ) :=
  Raw (f 0) (s 0) q n B R ∧
  ∀ l < j, ∀ x ∈ s (l+1), ∃ i : ι,
    HasDerivAt (axisLine (f l) x i) (f (l+1) x) 0 ∧
    ContDiff ℝ (n+1) (axisLine (f l) x i) ∧
    (∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) (axisLine (f l) x i) ((q:ℝ)⁻¹*t)‖ ≤ R) ∧
    ∀ a : Fin (n+1), update x i (x i + (q:ℝ)⁻¹ * (a.val:ℝ)) ∈ s l

theorem derivative_bound {f : ℕ → (ι → ℝ) → ℂ} {s : ℕ → Set (ι → ℝ)}
    {q n j : ℕ} {B R : ℝ} (hq : 0 < q) (hn : 0 < n) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : derivativeBox f s q n j B R) {x : ι → ℝ} (hx : x ∈ s j) :
    ‖f j x‖ ≤ (amplification n ^ (j+Fintype.card ι)) * ((q:ℝ)^j * (B+R/(q:ℝ)^(n+1))) := by
  have hc : Chain f s q n j B R := ⟨raw_grid hq h.1, raw_box hq h.1, h.2⟩
  have he := chain_bound hq hn hB hR hc j le_rfl x hx
  refine le_trans (le_add_of_nonneg_right (by positivity)) (he.trans ?_)
  rw [mul_pow, pow_add]
  exact le_of_eq (by ring)

/-- For any fixed order j, apply the estimate to successive dyadic differences.
The finite grid and derivative bounds hold on the indicated nested neighborhoods.
D ≥ 1 may be any integer upper bound for the derivative growth exponent. -/
theorem dyadic_uniform {f : ℕ → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (D B j : ℕ) (hD : 0 < D) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᶠ l in atTop,
      let q := gridSize (B+j+1) l
      let t := height l
      ∃ (a : ℕ → (ι → ℝ) → ℂ) (s : ℕ → Set (ι → ℝ)),
        U ⊆ s j ∧ (∀ x ∈ U, a j x = f (l+1) x - f l x) ∧
        derivativeBox a s q ((B+j+1)*D+j) j (M*((q:ℝ)^B/t)) (M*t^D)) :
    ∃ g, TendstoUniformlyOn f g atTop U := by
  let n := (B+j+1)*D+j
  let C := amplification n ^ (j+Fintype.card ι)
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (amp_one _)) _
  refine uniform_of_steps ((size_summable (A := B+j+1) (by omega)).mul_left
    (C*M*(1 + (2:ℝ)^((B+j+1)*D)))) ?_
  filter_upwards [h] with l hl
  intro x hx
  let q := gridSize (B+j+1) l
  let t := height l
  have hq : 0 < q := by unfold q gridSize; positivity
  have ht : 0 < height l := height_pos l
  have hn : 0 < (B+j+1)*D+j := by positivity
  obtain ⟨a,s,hu,ha,hb⟩ := hl
  rw [← ha x hx]
  have h1 := derivative_bound hq hn (by positivity) (by positivity) hb (hu hx)
  refine h1.trans ?_
  calc
    _ = C*M*((q:ℝ)^j*((q:ℝ)^B/t + t^D/(q:ℝ)^(n+1))) := by
        change C * ((q:ℝ)^j * (M*((q:ℝ)^B/t) + M*t^D/(q:ℝ)^(n+1))) = _
        ring
    _ ≤ C*M*((1 + (2:ℝ)^((B+j+1)*D)) * (q:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (dyadic_bound l D B j) (by positivity)
    _ = _ := by rw [← mul_assoc]

end QV.Grid
