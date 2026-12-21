import Rays

/-! From flatness on enough rays to flatness of all the angular derivatives. -/

noncomputable section
open Filter Asymptotics Set
open scoped Topology ComplexConjugate
namespace QV.Angular

def angle (z : ℂ) : ℂ := z / conj z

/-- The complex polynomial of total degree m on a ray in direction v. -/
def homogeneous (a : ℕ → ℕ → ℝ → ℂ) (m : ℕ) (r : ℝ) (v : ℂ) : ℂ :=
  (conj v)^m * evalAt (angle v) (fun j : Fin (m+1) => a m j.val r)

theorem homogeneous_expand (a : ℕ → ℕ → ℝ → ℂ) (m : ℕ) (r : ℝ) {v : ℂ} (hv : v ≠ 0) :
    homogeneous a m r v =
    ∑ j : Fin (m+1), v^j.val * (conj v)^(m-j.val) * a m j.val r := by
  unfold homogeneous evalAt angle
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  have hc : (conj v)^j.val ≠ 0 := pow_ne_zero _ (by simp [hv])
  have he : (conj v)^m = (conj v)^(m-j.val) * (conj v)^j.val := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hc, he]
  ring

def expansion (a : ℕ → ℕ → ℝ → ℂ) (N : ℕ) (v : ℂ) (r : ℝ) (m : Fin (N+1)) : ℂ :=
  (r : ℂ)^(2*m.val) * homogeneous a m.val r v

/-- At z=r²hv take Taylor to degree N. Each derivative increases the
    small-height cost by one inverse power of r. -/
def HasExpansion (F : ℝ → ℂ → ℂ) (v : ℕ → ℂ) (a : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ (N i : ℕ) (h : ℝ), 0 < h →
    (fun r : ℝ => F r ((r : ℂ)^2 * h * v i) - evalAt h (expansion a N (v i) r))
      =O[𝓝[>] 0] (fun r => r ^ ((N : ℝ) + 1 - B))

theorem smaller_power {A B : ℝ} (h : A ≤ B) :
    (fun r : ℝ => r ^ B) =O[𝓝[>] 0] (fun r : ℝ => r ^ A) := by
  apply IsBigO.of_bound'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  have h0 : 0 < r := hr
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  exact Real.rpow_le_rpow_of_exponent_ge h0 (le_of_lt hr') h

theorem cancel_power {f : ℝ → ℂ} {m : ℕ} {A : ℝ}
    (h : (fun r : ℝ => (r : ℂ)^m * f r) =O[𝓝[>] 0] (fun r => r ^ ((m : ℝ) + A))) :
    f =O[𝓝[>] 0] (fun r => r ^ A) := by
  obtain ⟨C, hc⟩ := h.bound
  apply IsBigO.of_bound C
  filter_upwards [hc, self_mem_nhdsWithin] with r hr h0
  have hp : 0 < r := h0
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    Real.rpow_add hp, Real.rpow_natCast, norm_mul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hp m), mul_left_comm] at hr
  exact le_of_mul_le_mul_left hr (pow_pos hp m)

theorem radial {F : ℝ → ℂ → ℂ} {v : ℕ → ℂ} {a : ℕ → ℕ → ℝ → ℂ}
    (he : HasExpansion F v a)
    (hf : ∀ i (h : ℝ), 0 < h → Flat (fun r => F r ((r : ℂ)^2 * h * v i)))
    (m i : ℕ) : Flat fun r => homogeneous a m r (v i) := by
  intro A
  obtain ⟨B, hB⟩ := he
  let D : ℝ := ((2 * m : ℕ) : ℝ) + A
  obtain ⟨k, hk⟩ := exists_nat_gt (D+B)
  let N := k+m
  have hn : D ≤ (N : ℝ) + 1 - B := by
    dsimp [N]; push_cast; linarith
  let z : Fin (N+1) → ℝ := fun j => (j.val : ℝ) + 1
  have hz : Function.Injective z := by
    intro j l h
    exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have hs : ∀ j, (fun r => evalAt (z j) (expansion a N (v i) r))
      =O[𝓝[>] 0] (fun r => r ^ D) := by
    intro j
    have hpos : 0 < z j := by unfold z; positivity
    have hrem := (hB N i (z j) hpos).trans (smaller_power hn)
    exact ((hf i _ hpos D).sub hrem).congr_left (fun r => by ring)
  have hm : m < N+1 := by unfold N; omega
  exact cancel_power (m := 2*m) (A := A)
    (recover (Complex.ofReal_injective.comp hz) (expansion a N (v i)) hs ⟨m,hm⟩)

/-- The second Vandermonde inversion separates equal-order Wirtinger terms. -/
theorem separate {F : ℝ → ℂ → ℂ} {v : ℕ → ℂ} {a : ℕ → ℕ → ℝ → ℂ}
    (hv : ∀ i, v i ≠ 0) (hi : Function.Injective (angle ∘ v))
    (he : HasExpansion F v a)
    (hf : ∀ i (h : ℝ), 0 < h → Flat (fun r => F r ((r : ℂ)^2 * h * v i)))
    (m j : ℕ) (hj : j ≤ m) : Flat (a m j) := by
  intro A
  have hz : Function.Injective (fun i : Fin (m+1) => angle (v i.val)) :=
    hi.comp Fin.val_injective
  refine recover hz (fun r (l : Fin (m+1)) => a m l.val r) ?_ ⟨j, Nat.lt_succ_of_le hj⟩
  intro i
  have hne : conj (v i.val) ≠ 0 := by simp [hv i.val]
  have hp := ((radial he hf m i.val).mul_const ((conj (v i.val))^m)⁻¹) A
  exact hp.congr_left fun r => inv_mul_cancel_left₀ (pow_ne_zero _ hne) _

end QV.Angular
