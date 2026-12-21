import PeriodPropagation

/-! Richardson elimination on a geometric mesh. The order k is allowed
to increase with n. The cost for a decaying sequence is bounded by a
constant to the k-th power independent of the rate of decay. -/
noncomputable section
open Metric Set Filter Topology
namespace QV.Period

abbrev Seq := ℕ → ℂ → ℂ

def removeMode (a : ℝ) (f : Seq) : Seq :=
  fun n z => (f (n+1) z - (a:ℂ)*f n z)/(1-(a:ℂ))

def blend (q : ℕ → ℝ) : ℕ → Seq → Seq
  | 0, f => f
  | k+1, f => removeMode (q k) (blend q k f)

def accelerated (q : ℕ → ℝ) (f : Seq) : Seq := fun n => blend q n f n

def mode (a : ℝ) (c : ℂ → ℂ) : Seq := fun n z => (a:ℂ)^n * c z

structure Ratios (q : ℕ → ℝ) (r : ℝ) : Prop where
  small : r < 1
  lo : ∀ i, 0 ≤ q i
  hi : ∀ i, q i ≤ r

variable {q : ℕ → ℝ} {r : ℝ}

theorem Ratios.ne (h : Ratios q r) (i : ℕ) : 1-(q i:ℂ) ≠ 0 := by
  rw [sub_ne_zero]
  exact_mod_cast ((h.hi i).trans_lt h.small).ne'

theorem blend_const (h : Ratios q r) (a : ℂ → ℂ) (k : ℕ) :
    blend q k (fun _ => a) = fun _ => a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blend, ih]
    funext n z
    rw [removeMode, div_eq_iff (h.ne k)]
    ring

theorem blend_sub (f g : Seq) (k : ℕ) :
    blend q k (f-g) = blend q k f - blend q k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blend, ih, blend, blend]
    funext n z
    simp only [Pi.sub_apply,removeMode]
    ring

theorem blend_add (f g : Seq) (k : ℕ) :
    blend q k (f+g) = blend q k f + blend q k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blend, ih, blend, blend]
    funext n z
    simp only [Pi.add_apply,removeMode]
    ring

theorem blend_mode (a : ℝ) (c : ℂ → ℂ) (k : ℕ) :
    ∃ b, blend q k (mode a c) = mode a b := by
  induction k with
  | zero => exact ⟨c,rfl⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨fun z => ((a:ℂ) - q k)*b z/(1-(q k:ℂ)), ?_⟩
    rw [blend, hb]
    funext n z
    simp only [removeMode, mode, pow_succ]
    ring

theorem blend_kill {i k : ℕ} (hi : i < k) (c : ℂ → ℂ) :
    blend q k (mode (q i) c) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blend]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rw [ih h]
      funext n z
      simp [removeMode]
    · obtain ⟨b,hb⟩ := blend_mode (q := q) (q i) c i
      rw [hb]
      funext n z
      simp [removeMode,mode,pow_succ]
      ring_nf
      simp

theorem blend_polynomial (h : Ratios q r) (c : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    {k J : ℕ} (hJ : J ≤ k) :
    blend q k ((fun _ => F) + ∑ i ∈ Finset.range J, mode (q i) (c i)) = fun _ => F := by
  induction J with
  | zero => simpa using blend_const h F k
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, blend_add, ih (by omega),
      blend_kill (show J < k by omega), add_zero]

theorem blend_holo (q : ℕ → ℝ) {f : Seq} {D : Set ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) D) (k n : ℕ) :
    DifferentiableOn ℂ (blend q k f n) D := by
  induction k generalizing n with
  | zero => exact hf _
  | succ k ih =>
    rw [blend]
    exact ((ih (n+1)).sub ((ih n).const_mul _)).div_const _

theorem blend_estimate (h : Ratios q r) {f : Seq} {U : Set ℂ} {A C B : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hBA : Real.exp A + 1 ≤ B*(1-r))
    (hf : ∀ n : ℕ, ∀ z ∈ U, ‖f n z‖ ≤ C*Real.exp (A*n))
    (k n : ℕ) (z : ℂ) (hz : z ∈ U) :
    ‖blend q k f n z‖ ≤ B^k * (C*Real.exp (A*n)) := by
  induction k generalizing n with
  | zero => rw [pow_zero,one_mul]; exact hf n z hz
  | succ k ih =>
    rw [blend,removeMode,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.ne k))]
    have h1 : 0 < 1-q k := sub_pos.mpr ((h.hi k).trans_lt h.small)
    rw [show ‖1-(q k:ℂ)‖ = 1-q k by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h1]]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.lo _)]
    refine (add_le_add (ih (n+1)) (mul_le_mul_of_nonneg_left (ih n) (h.lo k))).trans ?_
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, pow_succ]
    have hc : Real.exp A + q k ≤ B*(1-q k) :=
      (add_le_add le_rfl ((h.hi k).trans h.small.le)).trans
        (hBA.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (h.hi k)) hB.le))
    have he := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ B^k * (C*Real.exp (A*n)) by positivity)
    linarith

end QV.Period
