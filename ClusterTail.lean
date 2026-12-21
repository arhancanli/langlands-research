import Cluster

/-! Exact summation of the geometric majorant on pairs separated by two or more
periods. Forgetting the congruence on this tail only changes the constant. -/
noncomputable section
open Finset Filter
open scoped Topology

namespace QV.Orbit

def pairWeight (r : ℝ) (d : ℕ) (i : ℤ) :=
  r ^ i.natAbs * r ^ (i + d).natAbs

def profile (r : ℝ) (d : ℕ) := r ^ d * (d + 1 + 2 * (r^2 * (1-r^2)⁻¹))

def tail (r : ℝ) (m : ℕ) :=
  r ^ m * ((m + 1 + 2 * (r^2 * (1-r^2)⁻¹)) * (1-r)⁻¹ + r/(1-r)^2)

theorem convolution {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (d : ℕ) :
    HasSum (pairWeight r d) (profile r d) := by
  have h := hasSum_geometric_of_lt_one (sq_nonneg r) (show r^2 < 1 by nlinarith)
  have h1 : HasSum (fun i : ℕ => pairWeight r d i) (r ^ d * (1-r^2)⁻¹) := by
    convert h.mul_left (r ^ d) using 1
    funext i
    unfold pairWeight
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    omega
  have h2 : HasSum (fun i : ℕ => pairWeight r d (-(i+1:ℤ)))
      ((r ^ d * r^2) * (1-r^2)⁻¹ + d * r ^ d) := by
    have hp : (∑ i ∈ range d, pairWeight r d (-(i+1:ℤ))) = (d:ℝ) * r ^ d := by
      calc
        _ = ∑ _i ∈ range d, r ^ d := by
          refine sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          unfold pairWeight
          rw [← pow_add]
          congr 1
          omega
        _ = _ := by simp
    rw [← hp, ← hasSum_nat_add_iff (f := fun i : ℕ => pairWeight r d (-(i+1:ℤ))) d]
    convert h.mul_left (r ^ d * r ^ 2) using 1
    funext i
    unfold pairWeight
    rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  convert HasSum.of_nat_of_neg_add_one (f := pairWeight r d) h1 h2 using 1
  unfold profile
  have hp : r^2 < 1 := by nlinarith
  field_simp
  ring

theorem profile_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    HasSum (fun i : ℕ => profile r (m + i)) (tail r m) := by
  have hg := hasSum_geometric_of_lt_one hr hr'
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by simpa [Real.norm_of_nonneg hr])
  convert ((hg.mul_left ((m:ℝ) + 1 + 2 * (r^2 * (1-r^2)⁻¹))).add hd).mul_left (r^m) using 1
  funext i
  unfold profile
  rw [pow_add, Nat.cast_add]
  ring
  rfl

theorem wedge_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    HasSum (fun p : ℕ × ℤ => pairWeight r (m+p.1) p.2) (tail r m) := by
  let f := fun p : ℕ × ℤ => pairWeight r (m + p.1) p.2
  have hg : ∀ j : ℕ, HasSum (fun k : ℤ => f (j,k)) (profile r (m+j)) :=
    fun j => convolution hr hr' (m+j)
  have he : HasSum (fun j : ℕ => ∑' k : ℤ, f (j,k)) (tail r m) := by
    convert profile_sum hr hr' m using 1
    funext j
    exact (hg j).tsum_eq
  have h : Summable f := (summable_prod_of_nonneg (show 0 ≤ f from by
    intro p
    change 0 ≤ pairWeight r (m+p.1) p.2
    unfold pairWeight
    positivity)).2 ⟨fun j => (hg j).summable, he.summable⟩
  have hh := h.hasSum.prod_fiberwise hg
  rw [← hh.unique (profile_sum hr hr' m)]
  exact h.hasSum

def coord (m : ℕ) (c : ℤ) (p : ℤ × ℤ) := ((p.1 - p.2 - m).toNat, p.2 - c)

def pairs (s : Finset ℤ) (m : ℕ) :=
  (s ×ˢ s).filter fun p => p.2 + (m : ℤ) ≤ p.1

theorem majorant_bound {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {b : ℤ → ℂ} {c : ℤ}
    (hb : ∀ j, ‖b j‖ ≤ A * r ^ (j-c).natAbs) (n : ℕ) (s : Finset ℤ) :
    majorant n s b ≤ A^2 * tail r (2*n) := by
  let t := pairs s (2*n)
  let g := fun p : ℕ × ℤ => pairWeight r (2*n + p.1) p.2
  have h := wedge_sum hr hr' (2*n)
  have hle : (∑ p ∈ t.image (coord (2*n) c), g p) ≤ tail r (2*n) := by
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum _ fun p _ => by unfold g pairWeight; positivity
  have ht : ∀ p ∈ t, p.2 + ↑(2*n:ℕ) ≤ p.1 := fun _ hp => (mem_filter.mp hp).2
  have hinj : Set.InjOn (coord (2*n) c) (↑t : Set (ℤ × ℤ)) := by
    intro p hp q hq he
    have hp' := ht p hp
    have hq' := ht q hq
    simp only [coord, Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  rw [sum_image hinj] at hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (sq_nonneg A))
  have he : majorant n s b = ∑ p ∈ t, ‖b p.1‖ * ‖b p.2‖ := by
    unfold majorant t pairs
    rw [sum_filter, sum_product]
    simp only [sum_filter, mul_sum, mul_ite, mul_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [he, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hh : (p.2 - c) + (↑(2*n + (p.1 - p.2 - ↑(2*n:ℕ)).toNat : ℕ)) = p.1 - c := by
    have := ht p hp
    omega
  simp only [g, coord, pairWeight, hh]
  calc
    _ ≤ (A * r ^ (p.1-c).natAbs) * (A * r ^ (p.2-c).natAbs) :=
      mul_le_mul (hb p.1) (hb p.2) (norm_nonneg _) ((norm_nonneg _).trans (hb _))
    _ = _ := by ring

theorem cluster_bound {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {b : ℤ → ℂ} {c : ℤ}
    (hu : ∀ j, ‖1 + b j‖ = 1) (hb : ∀ j, ‖b j‖ ≤ A * r ^ (j-c).natAbs)
    {n : ℕ} (hn : 0 < n) (s : Finset ℤ) :
    ‖defect n s b‖ ≤ A^2 * tail r (2*n) :=
  (finite_error hn s hu).trans (majorant_bound hr hr' hb n s)

end QV.Orbit
