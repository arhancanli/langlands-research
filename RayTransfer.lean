import HeckeDefect

/-! Two sets of rational vertical identities, on the same ray. -/
noncomputable section
open Filter Set
open scoped Topology ComplexConjugate
namespace QV.Angular

def coord (h r : ℝ) : ℝ := (r^2 * h)⁻¹

theorem coord_large {h : ℝ} (hh : 0 < h) : Tendsto (coord h) (𝓝[>] 0) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp (f := fun r : ℝ => r^2*h)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun r : ℝ => r^2*h) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := (0:ℝ))).tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (pow_pos (show 0 < x from hx) _) hh

def rayEval (F : ℝ → ℂ → ℂ) (v : ℂ) (r t : ℝ) : ℂ := F r (v / (t : ℂ))

theorem coord_eval (F : ℝ → ℂ → ℂ) (v : ℂ) {h r : ℝ} (_hh : 0 < h) (_hr : 0 < r) :
    rayEval F v r (coord h r) = F r ((r:ℂ)^2 * h * v) := by
  unfold rayEval coord
  rw [Complex.ofReal_inv, div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm v]

/-- U and V are the two actual right-hand sides, before division by t.
    W is the common left-hand side. q is the size of the residue field.
    Neither flatness nor a Mellin continuation is assumed. -/
structure RaySystem (q : ℝ) (F : ℝ → ℂ → ℂ) (v : ℕ → ℂ) where
  U : ℝ → ℂ → ℂ
  V : ℝ → ℂ → ℂ
  W : ℕ → ℝ → ℝ → ℂ
  difference : ∀ r z, F r z = V r z - U r z
  eqU : ∀ i r, 0 < r → ∀ k : ℤ, 0 < 0 + q*k →
    W i r (0 + q*k) = rayEval U (v i) r (0 + q*k)
  eqV : ∀ i r, 0 < r → ∀ k : ℤ, 0 < 1 + q*k →
    W i r (1 + q*k) = rayEval V (v i) r (1 + q*k)
  bdU : ∀ i h, 0 < h → ∃ B, ∀ L, 0 < L →
    DiscBound (moved q 0 (coord h)
      (fun r t => W i r t - rayEval U (v i) r t)) L B
  bdV : ∀ i h, 0 < h → ∃ B, ∀ L, 0 < L →
    DiscBound (moved q 1 (coord h)
      (fun r t => W i r t - rayEval V (v i) r t)) L B
  bdF : ∃ B, ∀ i L, 0 < L → DiscBound (along F (v i)) L B

namespace RaySystem
variable {q : ℝ} {F : ℝ → ℂ → ℂ} {v : ℕ → ℂ} (R : RaySystem q F v)
include R

theorem flat_values (hq : 0 < q) (i : ℕ) (h : ℝ) (hh : 0 < h) :
    Flat fun r => F r ((r:ℂ)^2 * h * v i) := by
  obtain ⟨_,hu⟩ := R.bdU i h hh
  obtain ⟨_,hv⟩ := R.bdV i h hh
  have h' := compare_rays hq (coord_large hh) (F := R.W i) (G := rayEval R.U (v i))
    (H := rayEval R.V (v i)) (bound_of_discs hq hu) (bound_of_discs hq hv)
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k : ℤ, 0 < 0+q*k →
      R.W i r (0+q*k) = rayEval R.U (v i) r (0+q*k) from
        (eventually_mem_nhdsWithin.mono (fun r hr => R.eqU i r hr)))
    (eventually_mem_nhdsWithin.mono (fun r hr => R.eqV i r hr))
  refine h'.congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [coord_eval _ _ hh hr, coord_eval _ _ hh hr, R.difference]

theorem flat_coeff (hq : 0 < q) (hv : ∀ i, v i ≠ 0)
    (hi : Function.Injective (angle ∘ v))
    {a : ℕ → ℕ → ℝ → ℂ} (ht : Directional F v a)
    {m j : ℕ} (hj : j ≤ m) : Flat (a m j) := by
  obtain ⟨_, hb⟩ := R.bdF
  exact separate hv hi (discs_expansion hb ht) (R.flat_values hq) m j hj

end RaySystem

/-- For one residue b ≠ 0, use the Taylor coefficients of
    F(−b/π + z/π², r/P²) − F(z,r). A is the jet at −b/π at height r/P².
    The nonzero constant includes the factorials and the square of the scaling. -/
structure Residue (d : PrimeData) (m : ℕ) (D A : ℝ → ℂ) where
  z : ℂ
  u : ℂ
  hz : z ≠ 0
  hu : u ≠ conj u
  F : ℝ → ℂ → ℂ
  a : ℕ → ℕ → ℝ → ℂ
  sys : RaySystem (d.P^2) F (fun i => z / (1+u*i))
  coeffs : Directional F (fun i => z / (1+u*i)) a
  target : ∃ j, j ≤ m ∧ ∃ c : ℂ, c ≠ 0 ∧
    ∀ r, 0 < r → a m j r = c * (A r - d.scale m ^ 2 * D r)

theorem Residue.flat {d : PrimeData} {m : ℕ} {D A : ℝ → ℂ} (R : Residue d m D A) :
    Flat (fun r => A r - d.scale m ^ 2 * D r) := by
  obtain ⟨j,hj,c,hc,ha⟩ := R.target
  obtain ⟨hv,hi⟩ := directions R.hz R.hu
  have hf := R.sys.flat_coeff (pow_pos d.pos _) hv hi R.coeffs hj
  apply (hf.mul_const c⁻¹).congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [ha r hr, inv_mul_cancel_left₀ hc]

end QV.Angular
