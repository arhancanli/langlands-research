import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! Density of shifts with primitive numerator at a prime power.
A separate point of the original set is obtained in every punctured ball. -/
noncomputable section
open Complex Set
namespace QV.Mesh

variable {p : ℕ} {Ω : ℝ}

theorem choose_step (hp : 1 < p) (x : ℝ) :
    ∃ k : ℤ, ¬ (p:ℤ) ∣ k ∧ x < (k:ℝ) ∧ (k:ℝ) ≤ x + 2 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  by_cases h : (p:ℤ) ∣ ⌊x⌋+1
  · refine ⟨⌊x⌋+2, ?_, by push_cast; linarith, by push_cast; linarith⟩
    intro hh
    have hd := dvd_sub hh h
    rw [show ⌊x⌋+2-(⌊x⌋+1) = (1:ℤ) by ring] at hd
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hd)
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hp hp1
  · exact ⟨⌊x⌋+1,h,by push_cast; linarith, by push_cast; linarith⟩

def step (p H : ℕ) (Ω : ℝ) (k : ℤ) : ℝ := k * (Ω / (p:ℝ)^(H+1))

theorem small_step (hp : 1 < p) (hΩ : 0 < Ω) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∃ k : ℤ, ¬ (p:ℤ) ∣ k ∧ x < step p H Ω k ∧ step p H Ω k < x + ε := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  obtain ⟨H,hH⟩ := pow_unbounded_of_one_lt (2*Ω/ε) hp1
  have ht := hH.trans (pow_lt_pow_right₀ hp1 (Nat.lt_succ_self H))
  let Δ := Ω/(p:ℝ)^(H+1)
  have hpos : 0 < Δ := by unfold Δ; positivity
  have hδ : 2*Δ < ε := by
    unfold Δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    exact (div_lt_iff₀' hε).mp ht
  obtain ⟨k,hk,hl,hr⟩ := choose_step hp (x/Δ)
  refine ⟨H,k,hk,(div_lt_iff₀ hpos).mp hl,?_⟩
  change (k:ℝ)*Δ < x+ε
  have he := mul_le_mul_of_nonneg_right hr hpos.le
  rw [add_mul,div_mul_cancel₀ x hpos.ne'] at he
  linarith

def translate (α : ℂ) (x : ℝ) : ℂ := α - x*I

theorem translate_dist (α : ℂ) (x y : ℝ) :
    dist (translate α x) (translate α y) = |y-x| := by
  rw [Complex.dist_of_re_eq (by simp [translate]),Real.dist_eq]
  simp only [translate,Complex.sub_im,Complex.mul_im,ofReal_re,ofReal_im,
    I_re,I_im,mul_one,mul_zero,add_zero]
  congr 1
  ring

theorem vertical_punctured (hp : 1 < p) (hΩ : 0 < Ω) {α : ℂ} {S : Set ℂ}
    (h : ∀ H k, ¬ (p:ℤ) ∣ k → translate α (step p H Ω k) ∈ closure S) (x : ℝ) :
    translate α x ∈ closure (S \ {translate α x}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨H,k,hk,hl,hr⟩ := small_step hp hΩ x (half_pos hε)
  let y := step p H Ω k
  have h1 : 0 < y-x := sub_pos.mpr hl
  have h2 : y-x < ε/2 := sub_lt_iff_lt_add'.mpr hr
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp (h H k hk) _ h1
  have he : dist (translate α x) (translate α y) = y-x := by
    rw [translate_dist,abs_of_pos h1]
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · intro hzz
    have hze : z = translate α x := hzz
    rw [hze, dist_comm, he] at hz'
    exact (lt_irrefl _) hz'
  · exact (dist_triangle _ (translate α y) _).trans_lt
      (by rw [he]; exact (add_lt_add h2 (hz'.trans h2)).trans_eq (add_halves ε))

theorem vertical_whole (hp : 1 < p) (hΩ : 0 < Ω) {α : ℂ} {S : Set ℂ}
    (h : ∀ H k, ¬ (p:ℤ) ∣ k → translate α (step p H Ω k) ∈ closure S)
    (w : ℂ) (hw : w.re = α.re) : w ∈ closure (S \ {w}) := by
  have he : translate α (α.im-w.im) = w := by
    apply Complex.ext <;> simp [translate,hw]
  simpa only [he] using vertical_punctured hp hΩ h (α.im-w.im)

end QV.Mesh
