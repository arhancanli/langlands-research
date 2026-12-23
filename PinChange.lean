import Mathlib.Algebra.CharP.Reduced

noncomputable section
namespace QV.Principal

/- Affine coordinate tests over an extension field and a truncated
parameter algebra. The powers are iterates of Frobenius. -/
variable {K L R : Type*} [CommRing K] [CommRing L] [CommRing R]
variable (p r : ℕ)

theorem jet_constant [ExpChar R p] (a b : R) (h : (a-b)^(p^r)=0) :
    a^(p^r) = b^(p^r) := by
  rwa [←sub_eq_zero, ←sub_pow_expChar_pow]

theorem equal_powers [ExpChar L p] [IsReduced L] {x y : L}
    (h : x^(p^r)=y^(p^r)) : x=y := iterateFrobenius_inj L p r h

/-- The descent check on coordinate functions after a jet calculation. -/
theorem lift_point [ExpChar L p] [IsReduced L] (f : K →+* L)
    (x : L) (z : K) (hf : x^(p^r) = f z)
    (t : K) (ht : z = t^(p^r)) : x=f t := by
  apply equal_powers p r
  rw [←map_pow,←ht,hf]

theorem lift_chart [ExpChar L p] [IsReduced L] {ι : Type*} (f : K →+* L)
    (x : ι → L) (z : ι → K) (hf : ∀ i, x i^(p^r) = f (z i))
    (ht : ∀ i, ∃ t : K, z i=t^(p^r)) :
    ∃ t : ι → K, x=f ∘ t := by
  choose t he using ht
  exact ⟨t,funext (fun i => lift_point p r f _ _ (hf i) (t i) (he i))⟩

theorem adjust_arc [ExpChar K p] (x y a : K) (m : ℕ) :
    a*x^(m*p^r) + (y*x^m)^(p^r) = (a + y^(p^r))*x^(m*p^r) := by
  rw [mul_pow,←pow_mul,add_mul]

theorem subtraction [ExpChar K p] (x y : K) (m : ℕ) :
    (x-y^m)^(p^r) = x^(p^r) - y^(m*p^r) := by
  rw [sub_pow_expChar_pow,←pow_mul]

end QV.Principal
