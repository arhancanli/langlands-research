import Discs

/-! After evaluation on a shrinking ray, the derivative of order m at the
    origin is m! r^(2m) times the homogeneous Wirtinger polynomial. -/
noncomputable section
open Asymptotics Filter Set
open scoped Topology ComplexConjugate
namespace QV.Angular

def along (F : ℝ → ℂ → ℂ) (v : ℂ) (r h : ℝ) : ℂ :=
  F r ((r : ℂ)^2 * h * v)

def Directional (F : ℝ → ℂ → ℂ) (v : ℕ → ℂ) (a : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ i m (r : ℝ), 0 < r → iteratedDeriv m (along F (v i) r) 0 =
    m.factorial * ((r : ℂ)^(2*m) * homogeneous a m r (v i))

theorem discs_expansion {F : ℝ → ℂ → ℂ} {v : ℕ → ℂ} {a : ℕ → ℕ → ℝ → ℂ}
    {B : ℝ} (hd : ∀ i L, 0 < L → DiscBound (along F (v i)) L B)
    (ht : Directional F v a) : HasExpansion F v a := by
  refine ⟨B, ?_⟩
  intro N i h hp
  have hb := hd i h hp
  obtain ⟨C,hC,hf⟩ := hb.control hp (N+1)
  have hf' : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ (N+1) (along F (v i) r) (Icc 0 h) ∧
      ∀ y ∈ Icc 0 h, ‖iteratedDerivWithin (N+1) (along F (v i) r) (Icc 0 h) y‖
        ≤ C * ‖r ^ ((N:ℝ) + 1 - B)‖ := by
    filter_upwards [hf, self_mem_nhdsWithin] with r hr hr'
    have h0 : 0 < r := hr'
    simpa only [Nat.cast_succ, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
      using hr
  have hrem := remainderO hp.le hC (n := N) (g := fun r => r ^ ((N:ℝ) + 1 - B))
    hf' (x := fun _ => h) (Eventually.of_forall fun _ => right_mem_Icc.mpr hp.le)
  refine hrem.congr' ?_ EventuallyEq.rfl
  obtain ⟨c, _, hc, _, hdisc⟩ := hb
  filter_upwards [hdisc, self_mem_nhdsWithin] with r hr hr'
  have h0 : 0 < r := hr'
  have hz : (0:ℝ) ∈ Icc 0 h := left_mem_Icc.mpr hp.le
  have ht' : tcoeff N h (along F (v i) r) = expansion a N (v i) r := by
    funext j
    have hcc := ((hr 0 hz).derivatives (div_pos hc h0) j.val).1
    rw [tcoeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hp) hcc hz, ht i _ _ h0]
    exact inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_ne_zero j.val)) _
  rw [ht']
  rfl

/-- A sequence of directions of the form v/(1+u·i) separates all homogeneous terms
    if u is nonreal. For a residue c₀ use cᵢ = c₀ (1+q·i·θ), θ ∈ O nonreal. -/
theorem directions {v u : ℂ} (hv : v ≠ 0) (hu : u ≠ conj u) :
    let d : ℕ → ℂ := fun i => v / (1 + u * i)
    (∀ i, d i ≠ 0) ∧ Function.Injective (angle ∘ d) := by
  have hi : ∀ i : ℕ, 1 + u * i ≠ 0 := by
    intro i hi
    have hc := congrArg (starRingEnd ℂ) hi
    simp only [map_add, map_one, map_mul, map_natCast, map_zero] at hc
    have hn : (i : ℂ) ≠ 0 := by intro h; simp [h] at hi
    exact hu (mul_right_cancel₀ hn (add_left_cancel (hi.trans hc.symm)))
  have hj : ∀ i : ℕ, 1 + conj u * i ≠ 0 := by
    intro i
    simpa only [map_add, map_one, map_mul, map_natCast] using
      (show conj (1 + u * i) ≠ 0 by
        intro hz
        exact hi i ((starRingEnd ℂ).injective (hz.trans (map_zero _).symm)))
  have hc : conj v ≠ 0 := by simp [hv]
  refine ⟨fun i => div_ne_zero hv (hi i), ?_⟩
  intro i j h
  dsimp only [Function.comp_apply, angle] at h
  simp only [map_div₀, map_add, map_mul, map_one, map_natCast] at h
  field_simp [hv, hc, hi i, hi j, hj i, hj j] at h
  have hz : (u - conj u) * ((i : ℂ) - j) = 0 := by linear_combination -h
  exact Nat.cast_injective (R := ℂ)
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)))

end QV.Angular
