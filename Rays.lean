import Sampling

/-! Two arithmetic progressions of exact identities give a flat comparison
    at arbitrary real ray parameters with polynomial derivative estimates. -/

noncomputable section
open Asymptotics Filter Set
open scoped Topology
namespace QV.Angular

def Flat (f : ℝ → ℂ) : Prop := ∀ A : ℝ, f =O[𝓝[>] 0] (fun r => r ^ A)

theorem Flat.sub {f g : ℝ → ℂ} (hf : Flat f) (hg : Flat g) :
    Flat fun r => f r - g r := fun A => (hf A).sub (hg A)

theorem Flat.mul_const {f : ℝ → ℂ} (hf : Flat f) (c : ℂ) :
    Flat fun r => c * f r := fun A => (hf A).const_mul_left c

theorem Flat.congr {f g : ℝ → ℂ} (hf : Flat f) (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = g r) :
    Flat g := fun A => (hf A).congr' h EventuallyEq.rfl

theorem Flat.sum {ι : Type*} [Fintype ι] {a : ι → ℝ → ℂ} (ha : ∀ i, Flat (a i)) :
    Flat (fun r => ∑ i, a i r) := fun A => sumO (fun i => ha i A)

def base (q b y : ℝ) : ℝ := b + q * (⌊(y - b) / q⌋ : ℤ)
def width (q : ℝ) (n : ℕ) : ℝ := q * (n+1)
def moved (q b : ℝ) (x : ℝ → ℝ) (f : ℝ → ℝ → ℂ) (r u : ℝ) :=
  f r (base q b (x r) + u)

theorem base_le {q : ℝ} (hq : 0 < q) (b y : ℝ) : base q b y ≤ y := by
  have h := (le_div_iff₀ hq).mp (Int.floor_le ((y-b)/q))
  unfold base
  linarith

theorem lt_base_add {q : ℝ} (hq : 0 < q) (b y : ℝ) : y < base q b y + q := by
  have h := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one ((y-b)/q))
  unfold base
  linarith

/-- Polynomial derivative estimates after translating the origin to the grid
    point just below the desired evaluation, with fixed length for each order. -/
def RayBound (q b : ℝ) (x : ℝ → ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ContDiffOn ℝ (n+1) (moved q b x f r) (Icc 0 (width q n)) ∧
    ∀ y ∈ Icc 0 (width q n),
      ‖iteratedDerivWithin (n+1) (moved q b x f r) (Icc 0 (width q n)) y‖
        ≤ C * r ^ ((n : ℝ) + 1 - B)

theorem progression {q b : ℝ} (hq : 0 < q) {x : ℝ → ℝ} {f : ℝ → ℝ → ℂ}
    (hx : Tendsto x (𝓝[>] 0) atTop) (hd : RayBound q b x f)
    (hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℤ, 0 < b + q * k → f r (b + q * k) = 0) :
    Flat (fun r => f r (x r)) := by
  intro A
  obtain ⟨B, hB⟩ := hd
  obtain ⟨n, hn⟩ := exists_nat_gt (B + A)
  obtain ⟨C, hc, he⟩ := hB n
  have hw : q ≤ width q n := by unfold width; nlinarith [show 0 ≤ (n : ℝ) by positivity]
  have he' : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ContDiffOn ℝ (n+1) (moved q b x f r) (Icc 0 (width q n)) ∧
      ∀ y ∈ Icc 0 (width q n),
      ‖iteratedDerivWithin (n+1) (moved q b x f r) (Icc 0 (width q n)) y‖
        ≤ C * ‖r ^ A‖ := by
    filter_upwards [he, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr0 hr1
    have h0 : 0 < r := hr0
    refine ⟨hr.1, fun y hy => (hr.2 y hy).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 A)]
    exact Real.rpow_le_rpow_of_exponent_ge h0 (le_of_lt hr1) (by linarith)
  let node : Fin (n+1) → ℝ := fun i => q * (i.val : ℝ)
  have hi : Function.Injective node := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hq.ne' hij))
  have hn' : ∀ i, node i ∈ Icc 0 (width q n) := by
    intro i
    refine ⟨mul_nonneg hq.le (by positivity), mul_le_mul_of_nonneg_left ?_ hq.le⟩
    exact_mod_cast i.isLt.le
  have hz' : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), moved q b x f r (node i) = 0 := by
    intro i
    filter_upwards [hz, hx.eventually (eventually_gt_atTop q)] with r hr hr'
    let k : ℤ := ⌊(x r - b) / q⌋ + i.val
    have hk : base q b (x r) + node i = b + q * k := by
      simp only [base, node, k, Int.cast_add, Int.cast_natCast]
      ring
    unfold moved
    rw [hk]
    apply hr
    rw [← hk]
    linarith [(hn' i).1, lt_base_add hq b (x r)]
  have hδ : ∀ᶠ r in 𝓝[>] (0 : ℝ), x r - base q b (x r) ∈ Icc 0 (width q n) :=
    Eventually.of_forall fun r => ⟨sub_nonneg.mpr (base_le hq _ _),
      by linarith [lt_base_add hq b (x r)]⟩
  have hg := gridO (hq.le.trans hw) hc (g := fun r => r ^ A) he' hi hn' hz'
    (x := fun r => x r - base q b (x r)) hδ
  exact hg.congr_left fun r => by simp [moved]

theorem compare_rays {q : ℝ} (hq : 0 < q) {x : ℝ → ℝ} {F G H : ℝ → ℝ → ℂ}
    (hx : Tendsto x (𝓝[>] 0) atTop)
    (hd₀ : RayBound q 0 x (fun r t => F r t - G r t))
    (hd₁ : RayBound q 1 x (fun r t => F r t - H r t))
    (hz₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℤ, 0 < 0 + q * k →
        F r (0 + q * k) = G r (0 + q * k))
    (hz₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℤ, 0 < 1 + q * k →
        F r (1 + q * k) = H r (1 + q * k)) :
    Flat (fun r => H r (x r) - G r (x r)) := by
  have h₀ := progression hq hx hd₀
    (hz₀.mono fun _ hr k hk => sub_eq_zero.mpr (hr k hk))
  have h₁ := progression hq hx hd₁
    (hz₁.mono fun _ hr k hk => sub_eq_zero.mpr (hr k hk))
  exact (h₀.sub h₁).congr (Eventually.of_forall fun _ => by ring)

end QV.Angular
