import RayResidue
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Multiplying ray generators and reading the resulting ideal exponents. -/
noncomputable section
open NumberField FractionalIdeal Finset IsDedekindDomain
open scoped nonZeroDivisors
namespace QV.RayMultiply
open QV.RayResidue

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*}

theorem near_iff (t B : Ideal (𝓞 K)) (x : K) :
    Near t B x ↔ ∀ r ∈ B, ∃ z ∈ t,
      algebraMap (𝓞 K) K z = (x-1) * algebraMap (𝓞 K) K r := by
  rw [Near,spanSingleton_mul_le_iff]
  constructor
  · intro h r hr
    exact (mem_coeIdeal _).mp (h _ (mem_coeIdeal_of_mem _ hr))
  · intro h z hz
    obtain ⟨r,hr,rfl⟩ := (mem_coeIdeal _).mp hz
    exact (mem_coeIdeal _).mpr (h _ hr)

theorem near_mul {t B D : Ideal (𝓞 K)} {x y : K}
    (hx : Near t B x) (hy : Near t D y) : Near t (B*D) (x*y) := by
  rw [near_iff] at hx hy ⊢
  intro r hr
  refine Submodule.mul_induction_on (C:=fun r => ∃ z ∈ t,
    algebraMap (𝓞 K) K z = (x*y-1) * algebraMap (𝓞 K) K r) hr ?_ ?_
  · intro m hm n hn
    obtain ⟨p,hp,ep⟩ := hx _ hm
    obtain ⟨q,hq,eq⟩ := hy _ hn
    refine ⟨p*q+p*n+m*q,t.add_mem
      (t.add_mem (t.mul_mem_left _ hq) (t.mul_mem_right _ hp)) (t.mul_mem_left _ hq),?_⟩
    simp only [map_add,map_mul,ep,eq]
    ring
  · intro m n hm hn
    obtain ⟨p,hp,ep⟩ := hm
    obtain ⟨q,hq,eq⟩ := hn
    exact ⟨p+q,t.add_mem hp hq,by rw [map_add,ep,eq,map_add,mul_add]⟩

theorem near_product (t : Ideal (𝓞 K)) (B : ι → Ideal (𝓞 K)) (x : ι → K)
    (h : ∀ i, Near t (B i) (x i)) (s : Finset ι) :
    Near t (∏ i ∈ s, B i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,near_iff]
    exact fun _ _ => ⟨0,t.zero_mem,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact near_mul (h i) ih

theorem norm_product (x : ι → K) (h : ∀ i, |Algebra.norm ℚ (x i)| = 1)
    (s : Finset ι) : |Algebra.norm ℚ (∏ i ∈ s, x i)| = 1 := by
  rw [map_prod,abs_prod]
  exact prod_eq_one fun i _ => h i

theorem span_unit (u : (𝓞 K)ˣ) : spanSingleton (𝓞 K)⁰ (u:K) = 1 := by
  rw [← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr u.isUnit]
  simp

def order (p : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K p (spanSingleton (𝓞 K)⁰ x)

theorem unit_order (p : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) (x : K) :
    order p ((u:K)*x) = order p x := by
  unfold order
  rw [map_mul,span_unit,one_mul]

theorem order_product (p : HeightOneSpectrum (𝓞 K)) (x : ι → K)
    (hx : ∀ i, |Algebra.norm ℚ (x i)| = 1) (s : Finset ι) :
    order p (∏ i ∈ s, x i) = ∑ i ∈ s, order p (x i) := by
  unfold order
  rw [map_prod,FractionalIdeal.count_prod]
  intro i _
  apply spanSingleton_ne_zero_iff.mpr
  intro h
  have hh := hx i
  simp [h] at hh

end QV.RayMultiply
