import Directional
import Continuation

/-! The zeroth residue and the q-1 nonzero residues have different roles.
    Keep the powers of P in these terms explicit until after rescaling. -/
noncomputable section
open Asymptotics Filter Set
open scoped Topology
namespace QV.Angular

theorem Flat.dilate {f : ℝ → ℂ} (hf : Flat f) {p : ℝ} (hp : 0 < p) :
    Flat (fun x => f (p*x)) := by
  have ht : Tendsto (fun x : ℝ => p*x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have ht : Tendsto (fun x : ℝ => p*x) (𝓝[>] 0) (𝓝 (p * 0)) :=
        (continuousAt_const.mul continuousAt_id).continuousWithinAt
      simpa only [mul_zero] using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hp hx
  intro a
  obtain ⟨C,hC⟩ := (hf a).bound
  apply IsBigO.of_bound (C * ‖p ^ a‖)
  filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with x he hx
  have h0 : 0 < x := hx
  change ‖f (p*x)‖ ≤ C * ‖(p*x)^a‖ at he
  rw [Real.mul_rpow hp.le h0.le, norm_mul, ← mul_assoc] at he
  exact he

theorem Flat.power {f : ℝ → ℂ} (hf : Flat f) (k : ℕ) :
    Flat (fun y => (y : ℂ)^k * f y) := by
  intro a
  have hpow : (fun y : ℝ => (y : ℂ)^k) =O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with y hy hy'
    have h0 : 0 < y := hy
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, norm_one]
    exact pow_le_one₀ h0.le (le_of_lt hy')
  simpa only [one_mul] using hpow.mul (hf a)

def weight (m : ℕ) (D : ℝ → ℂ) (y : ℝ) : ℂ := (y:ℂ)^(m+1) * D y

namespace PrimeData
variable (d : PrimeData)
def scale (m : ℕ) : ℂ := (d.P : ℂ)^m * d.η

theorem scale_ne (m : ℕ) : d.scale m ≠ 0 := by
  have he : d.η ≠ 0 := norm_ne_zero_iff.mp (by rw [d.unitE]; exact one_ne_zero)
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr d.pos.ne')) he

/-- Index A by nonzero residues and evaluate its height at r/P². -/
def hecke {n : ℕ} (m : ℕ) (D : ℝ → ℂ) (A : Fin n → ℝ → ℂ) (y : ℝ) : Prop :=
  (d.P:ℂ) * (d.α+d.β) * D y = d.scale m * D (d.P*y) +
    (d.scale m)⁻¹ * (D (d.P⁻¹*y) + ∑ i, A i (d.P*y))

theorem identity {n m : ℕ} {D : ℝ → ℂ} {A : Fin n → ℝ → ℂ}
    (hn : (n:ℂ)+1 = (d.P:ℂ)^2) {y : ℝ} (h : d.hecke m D A y) :
    d.defect (weight m D) y =
    ((d.P:ℂ) * d.scale m)⁻¹ * ((y:ℂ)^(m+1) *
      ∑ i, (A i (d.P*y) - d.scale m ^ 2 * D (d.P*y))) := by
  have hp := Complex.ofReal_ne_zero.mpr d.pos.ne'
  have he : d.η ≠ 0 := norm_ne_zero_iff.mp (by rw [d.unitE]; exact one_ne_zero)
  have hn' : (n:ℂ) = (d.P:ℂ)^2 - 1 := eq_sub_of_add_eq hn
  have heq : (d.α+d.β) * D y =
      (d.scale m * D (d.P*y) + (d.scale m)⁻¹ *
        (D (d.P⁻¹*y) + ∑ i, A i (d.P*y))) / (d.P:ℂ) := by
    rw [eq_div_iff hp, mul_comm _ (d.P:ℂ), ← mul_assoc]
    exact h
  simp only [defect, weight, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn', smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_pow, inv_pow]
  rw [mul_left_comm (d.α+d.β), heq]
  unfold scale
  simp only [pow_succ]
  field_simp
  ring

theorem flat_defect {n m : ℕ} {D : ℝ → ℂ} {A : Fin n → ℝ → ℂ}
    (hn : (n:ℂ)+1 = (d.P:ℂ)^2)
    (h : ∀ y, 0 < y → d.hecke m D A y)
    (ha : ∀ i, Flat (fun r => A i r - d.scale m ^ 2 * D r)) :
    Flat (d.defect (weight m D)) := by
  have hs := Flat.sum (a := fun i r => A i r - d.scale m ^ 2 * D r) ha
  have hf := (((hs.dilate d.pos).power (m+1)).mul_const ((d.P:ℂ)*d.scale m)⁻¹)
  apply hf.congr
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (d.identity hn (h y hy)).symm

end PrimeData
end QV.Angular
