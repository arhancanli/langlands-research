import TowerDisc
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace QV.Tower3

/-! Nonconstant trace gives a nonzero discriminant polynomial,
including the possibility that every point initially has three
coincident eigenvalues. -/
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

omit [UniqueFactorizationMonoid R] in
theorem cancel_common (a u v c : R) (hc : c ≠ 0)
    (h : a*(c*u)^2*(c*v) = 2*(c*u)^3+(c*v)^3) :
    a*u^2*v = 2*u^3+v^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hc)
  calc
    _ = a*(c*u)^2*(c*v) := by ring
    _ = _ := h
    _ = c^3*(2*u^3+v^3) := by ring

omit [IsDomain R] in
theorem both_units (a u v : R) (h2 : IsUnit (2:R)) (cop : IsRelPrime u v)
    (h : a*u^2*v = 2*u^3+v^3) : IsUnit u ∧ IsUnit v := by
  have hp : u ∣ v^3 := by
    refine ⟨a*u*v-2*u^2,?_⟩
    linear_combination -h
  have hq : v ∣ 2*u^3 := by
    refine ⟨a*u^2-v^2,?_⟩
    linear_combination -h
  exact ⟨cop.pow_right.isUnit_of_dvd hp,
    isUnit_of_dvd_unit (cop.symm.pow_right.dvd_of_dvd_mul_right hq) h2⟩

open Polynomial
variable {K : Type*} [Field K]

theorem unit_constant (u : K[X]) (hu : IsUnit u) (s t : K) :
    eval s u = eval t u := by
  rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu), eval_C, eval_C]

theorem trace_rigid (a b : K[X]) (h2 : IsUnit (2:K[X])) (h9 : IsUnit (9:K[X]))
    (hd : disc a b = 0) (s t : K) : eval s a = eval t a := by
  by_cases hh : a^2-3*b = 0
  · have h := triple_relation a b
    rw [hh,hd] at h
    have hz : (a*b-9)^2 = 0 := by simpa using h
    have he : a*b = 9 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact unit_constant a (isUnit_of_dvd_unit ⟨b,he.symm⟩ h9) s t
  have hq := mul_ne_zero h2.ne_zero hh
  obtain ⟨u,v,c,hcop,hu,hv⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (a*b-9) _ hq
  have hc : c ≠ 0 := left_ne_zero_of_mul (hv ▸ hq)
  have h := double_equation a b hd
  dsimp only at h
  rw [← hu, ← hv] at h
  have hcanc := cancel_common a u v c hc h
  obtain ⟨u0,v0⟩ := both_units a u v h2 hcop hcanc
  have es := congrArg (eval s) hcanc
  have et := congrArg (eval t) hcanc
  simp only [eval_mul,eval_pow,eval_add,eval_ofNat] at es et
  rw [unit_constant u u0 s t, unit_constant v v0 s t] at es
  have un : eval t u ≠ 0 := (u0.map (evalRingHom t)).ne_zero
  have vn : eval t v ≠ 0 := (v0.map (evalRingHom t)).ne_zero
  exact mul_right_cancel₀ (pow_ne_zero 2 un)
    (mul_right_cancel₀ vn (es.trans et.symm))

theorem trace_witness (a b : K[X]) (h2 : IsUnit (2:K[X])) (h9 : IsUnit (9:K[X]))
    (s t : K) (ht : eval s a ≠ eval t a) : disc a b ≠ 0 :=
  fun hd => ht (trace_rigid a b h2 h9 hd s t)

end QV.Tower3
