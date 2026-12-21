import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.LocallyUniformLimit
import GridLimit

/-! Propagation of estimates by the three-lines theorem in logarithmic
coordinates. The outer disc admits any fixed exponential growth rate. -/
noncomputable section
open Complex Metric Set Filter Topology
open Complex.HadamardThreeLines
namespace QV.Period

theorem three_bound (f : ℂ → ℂ) (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : DifferentiableOn ℂ f (closedBall c b)) {P Q : ℝ}
    (hP : ∀ z ∈ closedBall c a, ‖f z‖ ≤ P)
    (hQ : ∀ z ∈ closedBall c b, ‖f z‖ ≤ Q)
    (x : ℂ) (hx : a < ‖x-c‖) (hx' : ‖x-c‖ ≤ b) :
    let t := (Real.log ‖x-c‖ - Real.log a)/(Real.log b - Real.log a)
    ‖f x‖ ≤ P^(1-t) * Q^t := by
  have hb := ha.trans hab
  have hxp := ha.trans hx
  have hne : x-c ≠ 0 := norm_pos_iff.mp hxp
  let φ : ℂ → ℂ := fun z => c+exp z
  let l := Real.log a
  let u := Real.log b
  have hl : l < u := Real.log_lt_log ha hab
  have hmaps {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.re ≤ Real.log t) :
      φ z ∈ closedBall c t := by
    rw [mem_closedBall, dist_eq_norm, show φ z - c = exp z by unfold φ; abel, norm_exp]
    exact (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log ht)
  have hm : MapsTo φ (verticalClosedStrip l u) (closedBall c b) :=
    fun _ hz => hmaps hb hz.2
  have hi : closure (verticalStrip l u) ⊆ verticalClosedStrip l u :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩) (isClosed_Icc.preimage continuous_re)
  have hc : DiffContOnCl ℂ (f ∘ φ) (verticalStrip l u) := by
    apply DifferentiableOn.diffContOnCl
    exact hd.comp ((show Differentiable ℂ φ by unfold φ; fun_prop).differentiableOn)
       (fun _ h => hm (hi h))
  have hB : BddAbove ((norm ∘ (f ∘ φ)) '' verticalClosedStrip l u) := by
    refine ⟨Q, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hQ _ (hm hz)
  have ht : log (x-c) ∈ verticalClosedStrip l u := by
    change l ≤ (log (x-c)).re ∧ (log (x-c)).re ≤ u
    rw [log_re]
    exact ⟨(Real.log_lt_log ha hx).le, Real.log_le_log hxp hx'⟩
  have he := norm_le_interp_of_mem_verticalClosedStrip' (a := P) (b := Q)
     hl ht hc hB (fun z hz => hP _ (hmaps ha (le_of_eq (show z.re = l from hz))))
       (fun z hz => hQ _ (hmaps hb (le_of_eq (show z.re = u from hz))))
  have hid : (f ∘ φ) (log (x-c)) = f x := by
    rw [Function.comp_apply, show φ (log (x-c)) = x by unfold φ; rw [exp_log hne]; abel]
  rw [hid, log_re] at he
  exact he

def Rate (f : ℕ → ℂ → ℂ) (U : Set ℂ) (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z ∈ U, ‖f n z‖ ≤ C * Real.exp (A*n)

def Fast (f : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop := ∀ B, Rate f U B

theorem combine_rates {A L B C t : ℝ} (h : 0 < C)
    (he : L*(1-t)+A*t ≤ B) (n : ℕ) :
    (C * Real.exp (L*n))^(1-t) * (C * Real.exp (A*n))^t ≤ C * Real.exp (B*n) := by
  rw [Real.mul_rpow h.le (Real.exp_pos _).le, Real.mul_rpow h.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add h, sub_add_cancel,
    Real.rpow_one, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)]

theorem find_inner_exponent (A B : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ L : ℝ, L ≤ B ∧ ∀ t ≤ r, L*(1-t)+A*t ≤ B := by
  let L := min (min A B) ((B-A*r)/(1-r))
  have ha : L ≤ A := (min_le_left _ _).trans (min_le_left _ _)
  have hb : L ≤ B := (min_le_left _ _).trans (min_le_right _ _)
  have hc : L*(1-r) ≤ B-A*r := (le_div_iff₀ (sub_pos.mpr hr)).mp (min_le_right _ _)
  refine ⟨L,hb,?_⟩
  intro t ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)]

theorem propagate {f : ℕ → ℂ → ℂ} {c : ℂ} {a r b A : ℝ}
    (ha : 0 < a) (har : a < r) (hrb : r < b)
    (hd : ∀ n, DifferentiableOn ℂ (f n) (closedBall c b))
    (h1 : Fast f (closedBall c a)) (h2 : Rate f (closedBall c b) A) :
    Fast f (closedBall c r) := by
  intro B
  have hab := har.trans hrb
  have hlo : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have ht : (Real.log r - Real.log a)/(Real.log b - Real.log a) < 1 := by
    rw [div_lt_one hlo, sub_lt_sub_iff_right]
    exact Real.log_lt_log (ha.trans har) hrb
  obtain ⟨L,hL,hl⟩ := find_inner_exponent A B ht
  obtain ⟨P,hP,hp⟩ := h1 L
  obtain ⟨Q,hQ,hq⟩ := h2
  let C := max P Q
  have hc : 0 < C := hP.trans_le (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro n x hx
  have hpa : ∀ z ∈ closedBall c a, ‖f n z‖ ≤ C*Real.exp (L*n) :=
    fun z hz => (hp n z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hqb : ∀ z ∈ closedBall c b, ‖f n z‖ ≤ C*Real.exp (A*n) :=
    fun z hz => (hq n z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [mem_closedBall, dist_eq_norm] at hx
  rcases le_or_gt ‖x-c‖ a with hxa|hxa
  · refine (hpa x (by rwa [mem_closedBall, dist_eq_norm])).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL (by positivity))) hc.le
  · refine (three_bound _ c ha hab (hd n) hpa hqb x hxa (hx.trans hrb.le)).trans ?_
    exact combine_rates hc (hl _ (div_le_div_of_nonneg_right
        (sub_le_sub (Real.log_le_log (ha.trans hxa) hx) le_rfl) hlo.le)) _

end QV.Period
