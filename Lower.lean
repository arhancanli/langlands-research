import RayTransfer

/-! Interpolate the same archimedean function on two cosets.
    The two functions U and V come from a finite vector and its lower
    unipotent translate. No Hecke eigenvector is needed. -/
noncomputable section
open Filter Set Asymptotics
open scoped Topology ComplexConjugate
namespace QV.Angular

structure LatticeShift where
  I : AddSubgroup ℂ
  c : ℂ
  u : ℂ
  hc : c ≠ 0
  hu : u ≠ conj u
  step : c*u ∈ I
  Q : ℕ
  pos : 0 < Q
  clears : (Q:ℂ)*c ∈ I

namespace LatticeShift
variable (d : LatticeShift)
def den (i : ℕ) : ℂ := d.c * (1 + d.u * i)
def dir (i : ℕ) : ℂ := (-1/d.c) / (1 + d.u * i)
theorem nonzero : ∀ i, d.dir i ≠ 0 :=
  (directions (div_ne_zero (neg_ne_zero.mpr one_ne_zero) d.hc) d.hu).1
theorem angles : Function.Injective (angle ∘ d.dir) :=
  (directions (div_ne_zero (neg_ne_zero.mpr one_ne_zero) d.hc) d.hu).2

theorem shift_mem (i : ℕ) : d.den i - d.c ∈ d.I := by
  have hm := d.I.nsmul_mem d.step i
  rw [nsmul_eq_mul] at hm
  convert hm using 1
  unfold den
  ring

theorem mult_mem (i : ℕ) (k : ℤ) :
    d.den i * ((0 + (d.Q:ℝ)*k : ℝ) : ℂ) ∈ d.I := by
  have hm := d.I.nsmul_mem (d.shift_mem i) d.Q
  rw [nsmul_eq_mul] at hm
  have h := d.I.zsmul_mem (d.I.add_mem hm d.clears) k
  rw [zsmul_eq_mul] at h
  convert h using 1
  push_cast
  ring

theorem mult_mem' (i : ℕ) (k : ℤ) :
    d.den i * ((1 + (d.Q:ℝ)*k : ℝ) : ℂ) - d.c ∈ d.I := by
  convert d.I.add_mem (d.shift_mem i) (d.mult_mem i k) using 1
  push_cast
  ring

theorem reciprocal (i : ℕ) (n : ℝ) :
    -1 / (d.den i * (n:ℂ)) = d.dir i / (n:ℂ) := by
  simp only [den, dir, div_eq_mul_inv, mul_inv]
  ring

theorem den_ne (i : ℕ) : d.den i ≠ 0 := by
  have hv : -1/d.den i ≠ 0 := by
    simpa using (show -1/(d.den i * ((1:ℝ):ℂ)) ≠ 0 by
      rw [d.reciprocal]; simpa using d.nonzero i)
  exact fun h => hv (by rw [h,div_zero])

end LatticeShift

def delta (U V : ℝ → ℂ → ℂ) (r : ℝ) (x : ℂ) := V r x - U r x

/-- Identity on two lattice cosets, plus holomorphic disks for the three
    families of values. W r c denotes the common left side. -/
structure LowerData (d : LatticeShift) where
  U : ℝ → ℂ → ℂ
  V : ℝ → ℂ → ℂ
  W : ℝ → ℂ → ℂ
  idU : ∀ c ∈ d.I, c ≠ 0 → ∀ r, 0 < r → W r c = U r (-1/c)
  idV : ∀ c, c - d.c ∈ d.I → c ≠ 0 → ∀ r, 0 < r → W r c = V r (-1/c)
  bu : ∀ i h, 0 < h → ∃ B, ∀ L, 0 < L →
    DiscBound (moved d.Q 0 (coord h)
      (fun r n => W r (d.den i * n) - rayEval U (d.dir i) r n)) L B
  bv : ∀ i h, 0 < h → ∃ B, ∀ L, 0 < L →
    DiscBound (moved d.Q 1 (coord h)
      (fun r n => W r (d.den i * n) - rayEval V (d.dir i) r n)) L B
  bf : ∃ B, ∀ i L, 0 < L → DiscBound (along (delta U V) (d.dir i)) L B
  a : ℕ → ℕ → ℝ → ℂ
  ht : Directional (delta U V) d.dir a

namespace LowerData
variable {d : LatticeShift} (R : LowerData d)
def rays : RaySystem d.Q (delta R.U R.V) d.dir where
  U := R.U
  V := R.V
  W i r n := R.W r (d.den i * n)
  difference _ _ := rfl
  eqU i r hr k hk := by
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [R.idU _ (d.mult_mem i k) (mul_ne_zero (d.den_ne i) hn) r hr, d.reciprocal]
    rfl
  eqV i r hr k hk := by
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [R.idV _ (d.mult_mem' i k) (mul_ne_zero (d.den_ne i) hn) r hr, d.reciprocal]
    rfl
  bdU := R.bu
  bdV := R.bv
  bdF := R.bf

theorem flat {j m : ℕ} (hj : j ≤ m) : Flat (R.a m j) :=
  R.rays.flat_coeff (by exact_mod_cast d.pos) d.nonzero d.angles R.ht hj

end LowerData
end QV.Angular
