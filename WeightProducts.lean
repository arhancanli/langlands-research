import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Regular

noncomputable section
namespace QV.Weights

open Finset
variable {R T D ι : Type*} [Ring R] [CommRing T] [CommRing D]

/-- The expression on the right is an expansion of the middle operator
    into pure translations. The coefficients can be included in the u's. -/
theorem open_middle {b u a c d : R} (s : Finset ι) (v : ι → R)
    (h : u * (a * c) = ∑ i ∈ s, v i) :
    (b * u * a) * (c * d) = ∑ i ∈ s, b * v i * d := by
  rw [← sum_mul, ← mul_sum, ← h]
  simp only [mul_assoc]

/-- Identify the Laurent symbol of an unknown middle factor from a
    single faithful spherical corner. The maps need not preserve one. -/
theorem read_translation [IsDomain D] (s : Finset ι) (rep : T →ₙ+* R)
    (faithful : Function.Injective rep) (ev : T →+* D)
    (x y : T) (terms : ι → T)
    (h : rep x * rep y = ∑ i ∈ s, rep (terms i))
    (d f z : D) (hd : d ≠ 0) (hf : f ≠ 0) (v : ι → D)
    (hx : ev x = d * f * z) (ht : ∀ i ∈ s, ev (terms i) = d * f * v i) :
    ∑ i ∈ s, v i = z * ev y := by
  rw [← map_mul, ← map_sum] at h
  have hh := congrArg ev (faithful h)
  rw [map_mul, hx, mul_assoc, map_sum, sum_congr rfl ht, ← mul_sum] at hh
  exact mul_left_cancel₀ (mul_ne_zero hd hf) hh.symm

/-- Close the same translation expansion in a second spherical corner. -/
theorem return_product (s : Finset ι) (rep : T →ₙ+* R)
    (ev : T →+* D) (separates : Function.Injective ev)
    (x y : R) (p : T) (terms : ι → T)
    (h : x * y = ∑ i ∈ s, rep (terms i))
    (d f z : D) (v : ι → D)
    (hm : ∑ i ∈ s, v i = z)
    (ht : ∀ i ∈ s, ev (terms i) = d * f * v i)
    (hp : ev p = d * f * z) :
    x * y = rep p := by
  rw [h, ← map_sum]
  apply congrArg rep
  apply separates
  rw [map_sum, sum_congr rfl ht, ← mul_sum, hm, hp]

/-- Shifting either member of a returning pair shifts its symbol once. -/
theorem shift_product (rep : T →ₙ+* R) (ev : T →+* D)
    (sep : Function.Injective ev) {p t u : T} {x y : R}
    (h : x * y = rep u) (hs : ev u = ev p * ev t) :
    x * y = rep p * rep t := by
  rw [h, ← map_mul, sep (hs.trans (map_mul ev p t).symm)]

theorem triple_slide {x z p q a b : R} (h : x * z = p * a)
    (h' : z * x = q * b) : p * a * x = x * (q * b) := by
  rw [← h, ← h', mul_assoc]

theorem inverse_denominator {x y p q : R} (hx : x * y = p)
    (hy : y * x = q) : p * x = x * q ∧ q * y = y * p := by
  rw [← hx, ← hy, mul_assoc, mul_assoc]
  exact ⟨rfl, rfl⟩

theorem translate_denominator {x y y' p q a b : R} (hx : x * y = p)
    (hy : y * x = q) (hx' : x * y' = p * a) (hy' : y' * x = q * b) :
    p * (a * x - x * b) = 0 := by
  have h := (inverse_denominator hx hy).1
  rw [mul_sub, ← mul_assoc, ← mul_assoc p x b, h, mul_assoc x q b, triple_slide hx' hy', sub_self]

variable {A B : Type*}

/-- Cut at an invertible denominator. The two maps may have different
    domains. This version works on cohomology without chosen bases. -/
theorem return_bijective (x : A → B) (y : B → A)
    (p : B → B) (q : A → A) (hp : Function.Surjective p)
    (hq : Function.Injective q)
    (hx : ∀ a, x (y a) = p a) (hy : ∀ a, y (x a) = q a) :
    Function.Bijective x := by
  constructor
  · intro a b hab
    apply hq
    rw [← hy, ← hy, hab]
  · intro b
    obtain ⟨c, rfl⟩ := hp b
    exact ⟨y c, hx c⟩

theorem return_intertwines (x : A → B) (y z : B → A)
    (p : B → B) (q : A → A) (a : B → B) (b : A → A)
    (hp : Function.Injective p)
    (hx : ∀ v, x (y v) = p v) (hy : ∀ v, y (x v) = q v)
    (hz : ∀ v, x (z v) = p (a v)) (ht : ∀ v, z (x v) = q (b v)) :
    ∀ v, a (x v) = x (b v) := by
  intro v
  apply hp
  rw [← hz, ht, ← hy, hx]

end QV.Weights
