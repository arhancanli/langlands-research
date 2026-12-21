import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The geometric displacement over a split pair of coordinates.
Specialization to z, conj z and a real height gives the inversion on H³. -/
noncomputable section
open Matrix
namespace QV.Grid
variable {K : Type*} [Field K]

structure Pt (K : Type*) where
  x : K
  xb : K
  y : K

def den (P : Pt K) := P.x * P.xb + P.y ^ 2
def invPt (P : Pt K) : Pt K := ⟨-P.xb / den P, -P.x / den P, P.y / den P⟩
def shift (P : Pt K) (a b : K) : Pt K := ⟨P.x-a,P.xb-b,P.y⟩

def moved (a b y : K) : Pt K :=
  ⟨a*y^2/(a*b+y^2), b*y^2/(a*b+y^2), y*(a*b)/(a*b+y^2)⟩

def nearPt (a b y : K) : Pt K := ⟨-1/a,-1/b,1/y⟩
def farPt (a b y : K) : Pt K := ⟨1/a,1/b,y/(a*b)⟩

theorem near_den {a b y : K} (h : a*b+y^2 ≠ 0) :
    den (moved a b y) = a*b*y^2/(a*b+y^2) := by
  unfold den moved
  dsimp
  field_simp
  ring

theorem far_den {a b y : K} (h : a*b+y^2 ≠ 0) :
    den (shift (moved a b y) a b) = (a*b)^2/(a*b+y^2) := by
  unfold den shift moved
  dsimp
  field_simp
  ring

theorem invert_near {a b y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (h : a*b+y^2 ≠ 0) : invPt (moved a b y) = nearPt a b y := by
  rw [invPt, near_den h]
  simp only [nearPt, moved, Pt.mk.injEq]
  have hswap : b*a+y^2 ≠ 0 := by rwa [mul_comm b a]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem invert_far {a b y : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : a*b+y^2 ≠ 0) :
    invPt (shift (moved a b y) a b) = farPt a b y := by
  rw [invPt, far_den h]
  simp only [farPt, shift, moved, Pt.mk.injEq]
  have hswap : b*a+y^2 ≠ 0 := by rwa [mul_comm b a]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

open scoped ComplexConjugate

theorem complex_den {c : ℂ} {y : ℝ} (hy : 0 < y) :
    c * conj c + (y:ℂ)^2 ≠ 0 := by
  rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg c) (sq_pos_of_pos hy)))

theorem invert_complex {c : ℂ} {y : ℝ} (hc : c ≠ 0) (hy : 0 < y) :
    invPt (moved c (conj c) y) = nearPt c (conj c) y ∧
    invPt (shift (moved c (conj c) y) c (conj c)) = farPt c (conj c) y := by
  have hb : conj c ≠ 0 := by simpa using hc
  exact ⟨invert_near hc hb (Complex.ofReal_ne_zero.mpr hy.ne') (complex_den hy),
         invert_far hc hb (complex_den hy)⟩

abbrev M (L : Type*) := Matrix (Fin 2) (Fin 2) L
variable {L : Type*} [CommRing L]
def N (u : L) : M L := !![1,u;0,1]
def B (u : L) : M L := !![1,0;u,1]
def W : M L := !![0,1;-1,0]

theorem weyl_upper (u : L) : (W : M L) * N (-u) = B u * W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, B, N, mul_apply, Fin.sum_univ_two]

theorem weyl_finite (u : L) : (W : M L) * N u = B (-u) * W := by
  simpa using weyl_upper (-u)

variable {E : Type*}
def D (F : E → Pt K → M L → ℂ) (wf : E → E) (V : E) (P : Pt K) (g : M L) :=
  F V P g - F (wf V) (invPt P) (W * g)

/-- The surviving T-component is g, with the whole -u translation on the left.
F and the two rational transformation laws are input data. -/
theorem displace (F : E → Pt K → M L → ℂ) (wf nf lf : E → E)
    (u : L) {a b y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (h : a*b+y^2 ≠ 0) (hfinite : ∀ V, wf (nf V) = lf (wf V))
    (upper : ∀ V P g, F V (shift P a b) (N (-u) * g) = F (nf V) P g)
    (lower : ∀ V g, F (lf V) (nearPt a b y) g = F V (farPt a b y) (B u * g))
    (V : E) (g : M L) :
    D F wf V (shift (moved a b y) a b) (N (-u) * g) =
      D F wf (nf V) (moved a b y) g := by
  unfold D
  rw [upper, invert_near ha hb hy h, invert_far ha hb h, hfinite, lower, ← mul_assoc,
    weyl_upper, mul_assoc]

end QV.Grid
