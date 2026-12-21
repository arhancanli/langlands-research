import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Complex.Basic

/-! A uniform error estimate for a product over periodic classes.
The complex two-point correlation survives with its sign. -/
noncomputable section
open Finset Filter
open scoped Topology

namespace QV.Orbit

def phase (n : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) (a : ℤ) :=
  ∏ i ∈ s with i % n = a, (1 + b i)

def orbit (n : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :=
  ∑ a ∈ range n, phase n s b a

def edges (n : ℕ) (s : Finset ℤ) := s.filter fun j => j - (n : ℤ) ∈ s

def defect (n : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :=
  orbit n s b - n - ∑ j ∈ s, b j - ∑ j ∈ edges n s, b j * b (j - n)

def majorant (n : ℕ) (s : Finset ℤ) (b : ℤ → ℂ) :=
  ∑ j ∈ s, ‖b j‖ * ∑ i ∈ s with i + (2:ℤ) * n ≤ j, ‖b i‖

theorem phase_estimate (s : Finset ℤ) {b : ℤ → ℂ} (hb : ∀ j, ‖1 + b j‖ = 1) :
    ‖(∏ i ∈ s, (1 + b i)) - 1‖ ≤ ∑ i ∈ s, ‖b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, show
          (1 + b j) * (∏ i ∈ s, (1 + b i)) - 1 =
          b j + (1 + b j) * ((∏ i ∈ s, (1 + b i)) - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hb, one_mul]
    exact add_le_add_right ih _

theorem gap {n : ℕ} {i j : ℤ} (h : i < j) (hr : i % n = j % n)
    (hne : i ≠ j - n) : i + 2 * (n : ℤ) ≤ j := by
  have hd : (n : ℤ) ∣ j - i := Int.modEq_iff_dvd.mp hr
  have h1 := Int.le_of_dvd (by omega) hd
  have h2 := Int.le_of_dvd (by omega) (dvd_sub hd (dvd_refl (n : ℤ)))
  omega

theorem before_estimate {n : ℕ} {s : Finset ℤ} {j : ℤ} {b : ℤ → ℂ}
    (hs : ∀ i ∈ s, i < j) (hb : ∀ i, ‖1 + b i‖ = 1) :
    ‖phase n s b (j % n) - 1 - (if j - (n:ℤ) ∈ s then b (j-n) else 0)‖ ≤
      ∑ i ∈ s with i + (2:ℤ)*n ≤ j, ‖b i‖ := by
  let t := s.filter fun i => i % n = j % n
  let a := j - (n : ℤ)
  have sub : t.erase a ⊆ s.filter (fun i => i + (2:ℤ) * n ≤ j) := by
    intro i hi
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    obtain ⟨his, he⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨his, gap (hs i his) he hne⟩
  refine le_trans (b := ‖(∏ i ∈ t.erase a, (1 + b i)) - 1‖) ?_
    ((phase_estimate _ hb).trans (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)))
  by_cases ha : a ∈ s
  · have hat : a ∈ t := mem_filter.mpr ⟨ha, by simp [a]⟩
    rw [ite_eq_left ha, phase, ← prod_erase_mul t (fun i => 1 + b i) hat]
    change ‖_ * (1 + b a) - 1 - b a‖ ≤ _
    rw [show (∏ i ∈ t.erase a, (1 + b i)) * (1 + b a) - 1 - b a =
          ((∏ i ∈ t.erase a, (1 + b i)) - 1) * (1 + b a) by ring, norm_mul, hb, mul_one]
  · have hat : a ∉ t := fun h => ha (mem_filter.mp h).1
    rw [ite_eq_right ha, sub_zero, erase_eq_of_notMem hat]
    exact le_rfl

theorem orbit_step {n : ℕ} (hn : 0 < n) {s : Finset ℤ} {j : ℤ} (b : ℤ → ℂ)
    (hj : j ∉ s) :
    orbit n (insert j s) b = orbit n s b + b j * phase n s b (j % n) := by
  have hn' : 0 < (n : ℤ) := by omega
  let a := (j % (n : ℤ)).toNat
  have ha : a ∈ range n := mem_range.mpr (by
    have := Int.emod_lt_of_pos j hn'
    unfold a
    omega)
  have he : (a : ℤ) = j % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  unfold orbit
  calc
    _ = ∑ i ∈ range n, (phase n s b i + if a = i then b j * phase n s b (j % n) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : a = i
      · subst i
        simp only [he, ite_true, phase, filter_insert, prod_insert (show j ∉
            s.filter (fun i => i % n = j % n) from fun h => hj (mem_filter.mp h).1)]
        ring
      · have hne : j % n ≠ (i : ℤ) := by omega
        simp [phase, filter_insert, h, hne]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left ha]

theorem finite_error {n : ℕ} (hn : 0 < n) (s : Finset ℤ) {b : ℤ → ℂ}
    (hb : ∀ i, ‖1 + b i‖ = 1) : ‖defect n s b‖ ≤ majorant n s b := by
  induction s using Finset.induction_on_max with
  | empty => simp [defect, orbit, phase, edges, majorant]
  | insert j s hlt ih =>
    have hj : j ∉ s := fun h => lt_irrefl _ (hlt _ h)
    have fe : edges n (insert j s) =
        if j - (n:ℤ) ∈ s then insert j (edges n s) else edges n s := by
      ext i
      by_cases h : i = j
      · subst i
        split <;> simp_all [edges, show j - (n : ℤ) ≠ j by omega]
      · by_cases hi : i ∈ s
        · have hne : i - (n:ℤ) ≠ j := by have := hlt i hi; omega
          split <;> simp [edges, h, hne]
        · split <;> simp [edges, h, hi]
    have fsum : (∑ i ∈ edges n (insert j s), b i * b (i - n)) =
        b j * (if j - (n:ℤ) ∈ s then b (j - n) else 0) +
          ∑ i ∈ edges n s, b i * b (i - n) := by
      rw [fe]
      split
      · rw [sum_insert (show j ∉ edges n s from fun h => hj (mem_filter.mp h).1)]
      · simp
    have fd : defect n (insert j s) b =
        b j * (phase n s b (j % n) - 1 - (if j - (n:ℤ) ∈ s then b (j-n) else 0)) +
          defect n s b := by
      unfold defect
      rw [fsum, orbit_step hn b hj, sum_insert hj]
      ring
    rw [fd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have fm : majorant n (insert j s) b =
        ‖b j‖ * (∑ i ∈ s with i + (2:ℤ)*n ≤ j, ‖b i‖) + majorant n s b := by
      unfold majorant
      rw [sum_insert hj, filter_insert, ite_eq_right (by omega)]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := hlt i hi
      rw [filter_insert, ite_eq_right (by omega)]
    rw [fm]
    exact add_le_add (mul_le_mul_of_nonneg_left (before_estimate hlt hb) (norm_nonneg _)) ih

end QV.Orbit
