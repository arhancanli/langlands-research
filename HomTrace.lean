import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

noncomputable section
namespace QV.Homogeneous

/- Trace additivity for inertia and the hyperbolic restriction identity.
A class stable under unipotent inertia is handled by filtration. -/
variable {F : Type*} [Field F]

def inertia (q a : F) := a - q*a

theorem inertia_factor (q a : F) : inertia q a = (1-q)*a := by
  rw [sub_mul,one_mul]; rfl

theorem inertia_sum (q a b : F) :
    inertia q (a+b) = inertia q a + inertia q b := by
  rw [inertia_factor,inertia_factor,inertia_factor,mul_add]

theorem subquotient_sum (q a b : F) :
    inertia q (a-b) = inertia q a - inertia q b := by
  rw [inertia_factor,inertia_factor,inertia_factor,mul_sub]

theorem kernel_cokernel {q total ker common coker : F}
    (hs : total = ker + common) (ht : q*total = common + coker) :
    ker - coker = inertia q total := by
  unfold inertia
  rw [ht,hs]
  abel

theorem unipotent_filtration (q : F) (l : List F) :
    (l.map (inertia q)).sum = (1-q)*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons,inertia_factor,mul_add]

theorem trace_identity {q zeroFiber oneFiber micro : F}
    (hq : q ≠ 1)
    (h : inertia q zeroFiber - inertia q micro = -((q-1)*oneFiber)) :
    micro = zeroFiber - oneFiber := by
  have h1 : (1-q) * (zeroFiber-micro) = (1-q)*oneFiber := by
    rw [← inertia_factor,subquotient_sum,h, ← neg_mul,neg_sub]
  have h2 := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq)) h1
  rw [← h2,sub_sub_cancel]

theorem trace_detection {q zeroFiber oneFiber micro : F}
    (hq : q ≠ 1)
    (h : inertia q zeroFiber - inertia q micro = -((q-1)*oneFiber))
    (hne : micro ≠ 0) : zeroFiber ≠ 0 ∨ oneFiber ≠ 0 := by
  by_cases h0 : zeroFiber = 0
  · right
    intro h1
    exact hne ((trace_identity hq h).trans (by rw [h0,h1,sub_self]))
  exact Or.inl h0

theorem point_detection {q micro : F} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (a : ι → F) (b : κ → F)
    (hq : q ≠ 1)
    (h : inertia q (∑ i ∈ s, a i) - inertia q micro = -((q-1)*(∑ j ∈ t, b j)))
    (hne : micro ≠ 0) : (∃ i ∈ s, a i ≠ 0) ∨ (∃ j ∈ t, b j ≠ 0) := by
  rcases trace_detection hq h hne with h0|h1
  · left
    exact Finset.exists_ne_zero_of_sum_ne_zero h0
  · right
    exact Finset.exists_ne_zero_of_sum_ne_zero h1

theorem filtered_trace_identity {q a b μ : F} (hq : q ≠ 1)
    (x y : List F) (hx : x.sum = a) (hy : y.sum = μ)
    (h : (x.map (inertia q)).sum - (y.map (inertia q)).sum = -((q-1)*b)) :
    μ = a-b := by
  rw [unipotent_filtration,unipotent_filtration,hx,hy,
    ← inertia_factor, ← inertia_factor] at h
  exact trace_identity hq h

end QV.Homogeneous
