import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Propagation of a coefficient through arbitrary further blocks.
The additive filtration is multiplicative and indexed by cleared valuations.
-/
noncomputable section
namespace QV.Cut
open Polynomial Finset

structure Steps (R : Type*) [CommRing R] where
  F : ℤ → AddSubgroup R
  dec : Antitone F
  mul : ∀ {u v : ℤ} {x y : R}, x ∈ F u → y ∈ F v → x*y ∈ F (u+v)

end QV.Cut
namespace QV.Cut.Steps
open Polynomial Finset
variable {R : Type*} [CommRing R] (V : QV.Cut.Steps R)

def bound (P : R[X]) (a s : ℤ) := ∀ l : ℕ, P.coeff l ∈ V.F (a+s*l)

def leading (P : R[X]) (a s : ℤ) (d : ℕ) :=
  V.bound P a s ∧ P.coeff d ∉ V.F (a+s*d+1)

def point (x : R) (a : ℤ) := ∀ b y, y*x ∈ V.F (b+a) → y ∈ V.F b

theorem bounds_mul {P Q : R[X]} {a b s t : ℤ}
    (hp : V.bound P a s) (hq : V.bound Q b t) (hst : s ≤ t) :
    V.bound (P*Q) (a+b) s := by
  intro d
  rw [coeff_mul]
  refine (V.F _).sum_mem fun ij hij => ?_
  obtain ⟨i,j⟩ := ij
  change P.coeff i * Q.coeff j ∈ _
  have h : i+j=d := mem_antidiagonal.mp hij
  rw [← h, Nat.cast_add]
  refine V.dec ?_ (V.mul (hp i) (hq j))
  linarith only [mul_le_mul_of_nonneg_right hst (Int.natCast_nonneg j)]

theorem leading_mul {P Q : R[X]} {a b s t : ℤ} {d : ℕ}
    (hp : V.leading P a s d) (hq : V.bound Q b t) (hst : s < t)
    (hpt : V.point (Q.coeff 0) b) : V.leading (P*Q) (a+b) s d := by
  refine ⟨V.bounds_mul hp.1 hq hst.le,?_⟩
  intro h
  let S := V.F (a+b+s*d+1)
  let term := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2
  have h0 : (d,0) ∈ antidiagonal d := mem_antidiagonal.mpr (Nat.add_zero _)
  have hlo : ∑ ij ∈ (antidiagonal d).erase (d,0), term ij ∈ S := by
    refine S.sum_mem fun ij hij => ?_
    obtain ⟨i,j⟩ := ij
    obtain ⟨hne,hin⟩ := mem_erase.mp hij
    have hd : i+j=d := mem_antidiagonal.mp hin
    have hj : 0<j := by
      by_contra! hle
      exact hne (Prod.ext (show i=d by omega) (show j=0 by omega))
    have hj' : (0:ℤ) < j := by omega
    unfold S term
    refine V.dec ?_ (V.mul (hp.1 i) (hq j))
    rw [← hd,Nat.cast_add]
    have := mul_lt_mul_of_pos_right hst hj'
    rw [mul_add]
    omega
  rw [coeff_mul,← sum_erase_add _ term h0] at h
  have ht := S.sub_mem h hlo
  rw [add_sub_cancel_left] at ht
  apply hp.2
  apply hpt
  rw [show a+s*d+1+b=a+b+s*d+1 by ring]
  exact ht

theorem leading_add {P Q : R[X]} {a s : ℤ} {d : ℕ}
    (hp : V.leading P a s d) (hq : V.bound Q (a+1) s) :
    V.leading (P+Q) a s d := by
  constructor
  · intro l
    rw [coeff_add]
    exact (V.F _).add_mem (hp.1 l) (V.dec (by omega) (hq l))
  · intro h
    rw [coeff_add] at h
    apply hp.2
    have h1 := V.dec (show a+s*d+1 ≤ a+1+s*d by omega) (hq d)
    simpa only [add_sub_cancel_right] using (V.F _).sub_mem h h1

theorem preserve {P P' Q Q' : R[X]} {a b s t g : ℤ} {d : ℕ}
    (hp : V.bound P' a s) (hd : V.leading (P'-P) (a+g) s d)
    (hq : V.bound Q b t) (hq' : V.bound Q' b t)
    (he : V.bound (Q'-Q) (b+g+1) t) (hst : s<t)
    (hpt : V.point (Q.coeff 0) b) :
    V.bound (P'*Q') (a+b) s ∧ V.leading (P'*Q'-P*Q) (a+b+g) s d := by
  refine ⟨V.bounds_mul hp hq' hst.le,?_⟩
  have ha := V.leading_mul hd hq hst hpt
  have hb := V.bounds_mul hp he hst.le
  rw [show a+g+b=a+b+g by ring] at ha
  rw [show a+(b+g+1)=a+b+g+1 by ring] at hb
  rw [show P'*Q'-P*Q=(P'-P)*Q+P'*(Q'-Q) by ring]
  exact V.leading_add ha hb

end QV.Cut.Steps
