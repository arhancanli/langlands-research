import SparseNodes
import GridDyadic

/-! Uniform convergence from adjacent differences on common, irregularly
spaced samples. H is dyadic, q=H² is the denominator of the selected
points, and only the coarser H-grid needs to be restored. -/
noncomputable section
open QV.Grid Set Filter Topology
namespace QV.Sparse

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def NearLine (n : ℕ) (H : ℝ) (g : ℝ → ℂ) (B R : ℝ) : Prop :=
  ContDiff ℝ (n+1) g ∧
  (∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) g ((H/3)⁻¹*t)‖ ≤ R) ∧
  ∃ m : Fin (n+1) → ℤ, ∀ i,
    ((2:ℝ)*(i.val+1)*H ≤ m i ∧ (m i:ℝ) ≤ (2*(i.val+1)+1)*H) ∧
    ‖g ((m i:ℝ)/H^2)‖ ≤ B

theorem restore_line (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H B R : ℝ) (g : ℝ → ℂ), 0 < H → 0 ≤ B → 0 ≤ R →
      NearLine n H g B R → ‖g 0‖ ≤ C * (B+R/H^(n+1)) := by
  obtain ⟨c,hc,h⟩ := missing_point n
  let a := (3:ℝ)^(n+1)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  refine ⟨1+c*a, by unfold a; simp [hc], ?_⟩
  rintro H B R g hH hB hR ⟨hs,hd,m,hm⟩
  let u : Fin (n+1) → ℝ := fun i => m i/H - 2*(i.val+1)
  have hu : u ∈ Icc 0 1 := by
    constructor
    · intro i
      exact sub_nonneg.mpr ((le_div_iff₀ hH).mpr (hm i).1.1)
    · intro i
      change u i ≤ 1
      unfold u
      rw [sub_le_iff_le_add, div_le_iff₀ hH, add_comm (1:ℝ)]
      exact (hm i).1.2
  have he : ∀ i, ‖zoom (H/3) g (pos u i)‖ ≤ B := by
    intro i
    have hi : (H/3)⁻¹ * pos u i = (m i:ℝ)/H^2 := by
      unfold pos u
      field_simp
      ring
    rw [zoom, hi]
    exact (hm i).2
  have hx := h u hu _ B _ hB (by positivity) (smooth_zoom (by positivity) hs hd) he
  rw [zoom, mul_zero] at hx
  have hr : R/(H/3)^(n+1) = a*(R/H^(n+1)) := by
    unfold a
    rw [div_pow]
    field_simp
  rw [hr] at hx
  have h₁ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB ha) hc
  have hp : 0 ≤ R/H^(n+1) := by positivity
  linarith

def Common (f : (ι → ℝ) → ℂ) (s : Set (ι → ℝ)) (H n : ℕ) (B R : ℝ) : Prop :=
  ∀ x ∈ s, ∀ v : ι → ℝ, (∀ i, |v i - x i| ≤ width n / H) →
    ((∃ a : ι → ℤ, v = fun i => (a i : ℝ)/H) →
      ∃ i : ι, NearLine n H (axisLine f v i) B R) ∧
    ∀ i : ι, ContDiff ℝ (n+1) (axisLine f v i) ∧
      ∀ t ∈ Icc 0 (width n), ‖iteratedDeriv (n+1) (axisLine f v i) ((H:ℝ)⁻¹*t)‖ ≤ R

theorem common_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : (ι → ℝ) → ℂ) (s : Set (ι → ℝ)) (H : ℕ) (B R : ℝ), 0 < H →
      0 ≤ B → 0 ≤ R → Common f s H n B R → ∀ x ∈ s, ‖f x‖ ≤ K*(B+R/(H:ℝ)^(n+1)) := by
  obtain ⟨C,hC,h⟩ := restore_line n
  let A := amplification n ^ Fintype.card ι
  have hA : 0 ≤ A := pow_nonneg (zero_le_one.trans (amp_one _)) _
  have hcn := zero_le_one.trans hC
  refine ⟨A*(1+C), by positivity, ?_⟩
  intro f s H B R hH hB hR hf x hx
  let E := B+R/(H:ℝ)^(n+1)
  have hE : 0 ≤ E := by unfold E; positivity
  have horig : Raw f s H n (C*E) R := by
    intro y hy v hv
    refine ⟨?_,(hf y hy v hv).2⟩
    intro hlo
    obtain ⟨i,hi⟩ := (hf y hy v hv).1 hlo
    have he := h H B R _ (by positivity) hB hR hi
    simpa only [axisLine, add_zero, Function.update_eq_self] using he
  have he := grid_point (offset_ok H x) (mul_nonneg hcn hE)
    (show 0 ≤ R/(H:ℝ)^(n+1) by positivity) (raw_box hH horig x hx) (raw_grid hH horig x hx)
  have hr : R/(H:ℝ)^(n+1) ≤ E := le_add_of_nonneg_left hB
  refine le_trans (le_add_of_nonneg_right (show 0 ≤ R/(H:ℝ)^(n+1) by positivity)) (he.trans ?_)
  change A*(C*E + R/(H:ℝ)^(n+1)) ≤ A*(1+C)*E
  rw [mul_assoc, add_mul, one_mul, add_comm E]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hA

theorem sparse_uniform {f : ℕ → (ι → ℝ) → ℂ} {U : Set (ι → ℝ)}
    (D B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᶠ l in atTop,
      let H := gridSize (4*B+4) l
      let t := height l
      Common (fun x => f (l+1) x - f l x) U H ((4*B+4)*D)
        (M*(((H:ℝ)^2)^B/t)) (M*t^D)) :
    ∃ g, TendstoUniformlyOn f g atTop U := by
  obtain ⟨K,hK,hc⟩ := common_bound (ι := ι) ((4*B+4)*D)
  refine uniform_of_steps ((size_summable (A := 4*B+4) (by omega)).mul_left
    (K*M*(1 + (2:ℝ)^((4*B+4)*D)))) ?_
  filter_upwards [h] with l hl
  intro x hx
  let H := gridSize (4*B+4) l
  let t := height l
  have hH : 0 < H := by unfold H gridSize; positivity
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have ht : 0 < t := height_pos _
  have hstep := hc _ _ _ _ _ hH (by positivity) (by positivity) hl x hx
  have hd := dyadic_bound l D (4*B+3) 0
  simp only [pow_zero, one_mul, Nat.add_zero, show 4*B+3+1 = 4*B+4 by omega] at hd
  have he : ((H:ℝ)^2)^B ≤ (H:ℝ)^(4*B+3) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hH' (by omega)
  refine hstep.trans ?_
  calc
    _ = K*M*((((H:ℝ)^2)^B/t) + t^D/(H:ℝ)^((4*B+4)*D+1)) := by
        change K*(M*(((H:ℝ)^2)^B/t)+M*t^D/(H:ℝ)^((4*B+4)*D+1)) = _
        ring
    _ ≤ K*M*((1 + (2:ℝ)^((4*B+4)*D)) * (H:ℝ)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (add_le_add (div_le_div_of_nonneg_right he ht.le) le_rfl).trans hd
    _ = _ := by rw [← mul_assoc]

end QV.Sparse
