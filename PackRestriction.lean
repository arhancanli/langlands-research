import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp

/-! From the determinant-fiber pairing to the fixed-space rule.
Neither invariance of restriction nor the projection formula is assumed. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace QV.Packets

variable {X V W : Type*} [Group X] [Fintype X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (T : X →* Module.End ℂ V) (R : V →ₗ[ℂ] W)

def count (X : Type*) [Fintype X] := (Fintype.card X : ℂ)
theorem count_ne (X : Type*) [Group X] [Fintype X] : count X ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

def mean (x : V) := (count X)⁻¹ • ∑ i, T i x

theorem mean_invariant (x : V) (g : X) : T g (mean T x) = mean T x := by
  rw [mean, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i => ?_
  change _ = T (g*i) x
  rw [map_mul,Module.End.mul_apply]

theorem mean_on_orbit (x : V) (g : X) : mean T (T g x) = mean T x := by
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun i => ?_
  change _ = T (i*g) x
  rw [map_mul,Module.End.mul_apply]

theorem mean_fixed (x : V) (h : ∀ i, T i x = x) : mean T x = x := by
  simp only [mean,h,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (count_ne X) x

theorem mean_idem (x : V) : mean T (mean T x) = mean T x :=
  mean_fixed T _ (mean_invariant T x)

theorem sum_mean (x : V) : (∑ i, T i x) = count X • mean T x := by
  rw [mean, smul_inv_smul₀ (count_ne X)]

def pairing : Prop := ∀ x y, ⟪R x, R y⟫_ℂ = ∑ i, ⟪x,T i y⟫_ℂ

variable {T R}
theorem restriction_gram (h : pairing T R) (x y : V) :
    ⟪R x, R y⟫_ℂ = count X * ⟪x,mean T y⟫_ℂ := by
  rw [h, ← inner_sum, sum_mean, inner_smul_right]

theorem restriction_zero (h : pairing T R) (x : V) : R x = 0 ↔ mean T x = 0 := by
  constructor
  · intro hx
    have e := restriction_gram h (mean T x) x
    rw [hx,inner_zero_right] at e
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (count_ne X))
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [restriction_gram h,hx,inner_zero_right,mul_zero]

theorem same_image (h : pairing T R) (x y : V) :
    R x = R y ↔ mean T x = mean T y := by
  have hs : mean T (x-y) = mean T x - mean T y := by
    simp only [mean, map_sub, sum_sub_distrib, smul_sub]
  rw [← sub_eq_zero,← map_sub,restriction_zero h,hs,sub_eq_zero]

theorem restriction_average (h : pairing T R) (x : V) : R (mean T x) = R x :=
  (same_image h _ _).mpr (mean_idem T x)

theorem restriction_orbit (h : pairing T R) (x : V) (g : X) : R (T g x) = R x :=
  (same_image h _ _).mpr (mean_on_orbit T x g)

theorem unique_fixed_preimage (h : pairing T R) (x : V) :
    ∃! z : V, (∀ i, T i z = z) ∧ R z = R x := by
  refine ⟨mean T x, ⟨mean_invariant T x, restriction_average h x⟩, ?_⟩
  rintro z ⟨hz,hr⟩
  exact (mean_fixed T z hz).symm.trans ((same_image h _ _).mp hr)

theorem fixed_pairing (h : pairing T R) (x y : V) (hy : ∀ i, T i y = y) :
    ⟪R x, R y⟫_ℂ = count X * ⟪x,y⟫_ℂ := by
  rw [restriction_gram h, mean_fixed T y hy]

theorem label_survives (h : pairing T R) (x : V) (hx : x ≠ 0)
    (a : X → ℂ) (ha : ∀ i, T i x = a i • x) :
    R x ≠ 0 ↔ ∀ i, a i = 1 := by
  constructor
  · intro hr i
    have e := restriction_orbit h x i
    rw [ha,map_smul] at e
    exact (smul_left_injective ℂ hr) (e.trans (one_smul ℂ (R x)).symm)
  · intro he
    rw [Ne,restriction_zero h,mean_fixed T x (fun i => by rw [ha,he,one_smul])]
    exact hx

theorem local_product {ι : Type*} (h : pairing T R) (x : V) (hx : x ≠ 0)
    (s : Finset ι) (a : ι → X → ℂ)
    (ha : ∀ i, T i x = (∏ v ∈ s, a v i) • x) :
    R x ≠ 0 ↔ ∀ i, (∏ v ∈ s, a v i) = 1 :=
  label_survives h x hx _ ha

end QV.Packets
