import ClusterLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Phase reconstruction and a uniform estimate from two contracting embeddings. -/
noncomputable section
open Finset Filter
open scoped Topology

namespace QV.Orbit

def e (x : ℝ) := Complex.exp (x * Complex.I)

def angle (x y r : ℝ) (n a : ℕ) :=
  (y * r ^ a + x * r ^ (n-a)) * (1 - r ^ n)⁻¹

def exponent (x y r : ℝ) (n a : ℕ) (k : ℤ) :=
  if k < 0 then x * r ^ (-(a + (n:ℤ)*k)) else y * r ^ (a + (n:ℤ)*k)

def jump (x r : ℝ) (j : ℤ) := e (x * r ^ (-j)) - 1

theorem sum_exp {ι : Type*} {u : ι → ℝ} {t : ℝ} (h : HasSum u t) :
    HasProd (fun i => e (u i)) (e t) := by
  have hc : Continuous e := by unfold e; fun_prop
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, u i) atTop (𝓝 t) := h
  have hu := (hc.tendsto t).comp ht
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, e (u i)) atTop (𝓝 (e t))
  simpa only [Function.comp_def, e, Complex.ofReal_sum, sum_mul, Complex.exp_sum] using hu

theorem angle_sum (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {n a : ℕ} (ha : a < n) :
    HasSum (exponent x y r n a) (angle x y r n a) := by
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hr n) (pow_lt_one₀ hr hr' (by omega : n ≠ 0))
  rw [angle, add_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg.mul_left (y * r^a) using 1
    funext k
    rw [exponent, ite_eq_right (by omega)]
    simp only [← Nat.cast_mul, ← Nat.cast_add, zpow_natCast, pow_add, pow_mul, mul_assoc]
  · convert hg.mul_left (x * r^(n-a)) using 1
    funext k
    rw [exponent, ite_eq_left (by omega)]
    have he : -((a:ℤ) + (n:ℤ) * (-(k+1:ℤ))) = ↑(n-a+n*k:ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha.le]
      ring
    rw [he, zpow_natCast, pow_add, pow_mul, mul_assoc]

theorem lift_phase {x y r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {n a : ℕ} (ha : a < n)
    (he : ∀ j : ℤ, e (x * r ^ (-j)) = e (y * r ^ j)) :
    HasProd (fun j : ℤ => if j % n = (a : ℤ) then 1 + jump x r j else 1)
      (e (angle x y r n a)) := by
  let u := fun k : ℤ => (a : ℤ) + n * k
  have hn : (n:ℤ) ≠ 0 := by omega
  have hu : Function.Injective u := by
    intro k l hk
    exact mul_left_cancel₀ hn (add_left_cancel hk)
  have hm : (a:ℤ) % n = a := Int.emod_eq_of_lt (by omega) (by omega)
  have hz : ∀ j ∉ Set.range u, (if j % n = (a : ℤ) then 1 + jump x r j else 1) = 1 := by
    intro j hj
    refine ite_eq_right fun h => hj ⟨j / n, ?_⟩
    unfold u
    rw [← h, Int.emod_add_mul_ediv]
  refine (hu.hasProd_iff hz).mp ?_
  convert sum_exp (angle_sum x y hr hr' ha) using 1
  funext k
  have hk : u k % n = (a : ℤ) := by
    unfold u
    rw [Int.add_mul_emod_self_left, hm]
  simp only [Function.comp_apply, hk, ite_true, jump, add_sub_cancel]
  unfold exponent
  split
  · rfl
  · exact he (u k)

theorem compatible {x y r : ℝ}
    (ht : ∀ j : ℤ, ∃ k : ℤ, x * r ^ (-j) - y * r ^ j = k * (2 * Real.pi)) :
    ∀ j : ℤ, e (x * r ^ (-j)) = e (y * r ^ j) := by
  intro j
  obtain ⟨k,hk⟩ := ht j
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨k, ?_⟩
  rw [sub_eq_iff_eq_add'.mp hk]
  push_cast
  ring

end QV.Orbit
