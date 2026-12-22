import Mathlib.Algebra.Field.Basic

noncomputable section
namespace QV.Short

/- Alternating matrices of the two coadjoint forms after reducing
Chevalley coefficients in characteristic three. Upper-case root names
are negative roots. H and K refer to the two simple coroots. -/
variable {F : Type*} [Field F]

structure Tangent (F : Type*) where
  H : F
  K : F
  a : F
  b : F
  v : F
  u : F
  l : F
  m : F
  A : F
  B : F
  V : F
  U : F
  L : F
  M : F

def zeroVector : Tangent F := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def principal (x : Tangent F) : Tangent F :=
  ⟨-x.a,-x.a-x.b,x.H+x.K,x.K,x.B,-x.V,x.U,-x.L,0,-x.v,x.u,-x.l,x.m,0⟩

def exceptional (c : F) (x : Tangent F) : Tangent F :=
  ⟨-x.a-x.v,-x.a+x.v,x.H+x.K+x.b,-x.a+c*x.B,x.H-x.K+x.B,x.A-x.V,
    x.U+c*x.L,x.U-c*x.M,-x.u,-x.v-c*x.b,x.u,-x.l-x.m,-c*x.l,c*x.m⟩

theorem principal_kernel (x : Tangent F) :
    principal x = zeroVector ↔
    x = ⟨0,0,0,0,0,0,0,0,x.A,0,0,0,0,x.M⟩ := by
  cases x
  simp only [principal, zeroVector,Tangent.mk.injEq]
  constructor
  · rintro ⟨ea,eb,eh,ek,eB,eV,eU,eL,_,ev,eu,el,em,_⟩
    simp_all
  · intro h
    simp_all

theorem plus_minus {r s : F} (ht : (2:F) ≠ 0)
    (hp : r + s = 0) (hm : r - s = 0) : r = 0 ∧ s = 0 := by
  have e := sub_eq_zero.mp hm
  rw [e, ← two_mul] at hp
  have z := (mul_eq_zero.mp hp).resolve_left ht
  exact ⟨e.trans z,z⟩

def negative_pair (c r s : F) : Tangent F :=
  ⟨0,0,0,0,0,0,0,0,r,0,r,s,-(c⁻¹*s),c⁻¹*s⟩

theorem exceptional_contains {c : F} (hc : c ≠ 0) (r s : F) :
    exceptional c (negative_pair c r s) = zeroVector := by
  simp [exceptional,negative_pair,zeroVector,hc]

theorem exceptional_kernel {c : F} (hc : c ≠ 0) (ht : (2:F) ≠ 0)
    (x : Tangent F) :
    exceptional c x = zeroVector ↔ x = negative_pair c x.A x.U := by
  constructor
  · intro h
    simp only [exceptional,zeroVector,Tangent.mk.injEq] at h
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,_,_,e13,e14⟩ := h
    obtain ⟨ea,ev⟩ := plus_minus ht e2 e1
    have ea' := neg_eq_zero.mp ea
    have eB : x.B = 0 := (mul_eq_zero.mp (by simpa [ea'] using e4 : c*x.B=0)).resolve_left hc
    have eb : x.b = 0 := (mul_eq_zero.mp (by simpa [ev] using e10 : c*x.b=0)).resolve_left hc
    rw [eb,add_zero] at e3
    rw [eB,add_zero] at e5
    obtain ⟨eh,ek⟩ := plus_minus ht e3 e5
    have el := (mul_eq_zero.mp e13).resolve_left (neg_ne_zero.mpr hc)
    have em := (mul_eq_zero.mp e14).resolve_left hc
    have eu := neg_eq_zero.mp e9
    have eV := (sub_eq_zero.mp e6).symm
    have eL : x.L = -(c⁻¹*x.U) := by
      apply mul_left_cancel₀ hc
      rw [mul_neg, ← mul_assoc,mul_inv_cancel₀ hc,one_mul]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e7)
    have eM : x.M = c⁻¹*x.U := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
      exact (sub_eq_zero.mp e8).symm
    cases x
    simp_all [negative_pair]
  · intro h
    rw [h]
    exact exceptional_contains hc _ _

theorem toral_tangent_vanishes {c : F} (hc : c ≠ 0) (ht : (2:F) ≠ 0)
    {x : Tangent F} (h : exceptional c x = zeroVector) : x.K = 0 := by
  rw [(exceptional_kernel hc ht x).mp h]
  rfl

theorem slice_separates {c : F} (hc : c ≠ 0) (ht : (2:F) ≠ 0)
    {x : Tangent F} (h : exceptional c x = zeroVector)
    (ha : x.A = 0) (hu : x.U = 0) : x = zeroVector := by
  rw [(exceptional_kernel hc ht x).mp h,ha,hu]
  simp [negative_pair,zeroVector]

end QV.Short
