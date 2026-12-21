import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility

/-! Classification of the possible local lattices of a rank-one spectral
module over a quadratic order, including orders in inseparable extensions. -/
namespace QV.Supply
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem has_unit (L : Submodule R S) (I J : Ideal S)
    (h : ∀ x : S, x ∉ I → x ∉ J → IsUnit x)
    (hi : ∃ x ∈ L, x ∉ I) (hj : ∃ x ∈ L, x ∉ J) : ∃ u : Sˣ, u.val ∈ L := by
  have go : ∀ x ∈ L, x ∉ I → x ∉ J → ∃ u : Sˣ, u.val ∈ L := by
    intro x hx h₁ h₂
    obtain ⟨u, rfl⟩ := h x h₁ h₂
    exact ⟨u,hx⟩
  obtain ⟨x,hx,hi⟩ := hi
  obtain ⟨y,hy,hj⟩ := hj
  by_cases h₁ : x ∈ J
  · by_cases h₂ : y ∈ I
    · refine go (x+y) (L.add_mem hx hy) ?_ ?_
      · intro hm
        exact hi (by simpa using I.sub_mem hm h₂)
      · intro hm
        exact hj (by simpa using J.sub_mem hm h₁)
    · exact go y hy h₂ hj
  · exact go x hx hi h₁

def coefficients (L : Submodule R S) (u e : S) : Ideal R where
  carrier := {a | a • (u * e) ∈ L}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x+y) • (u*e) ∈ L
    rw [add_smul]; exact L.add_mem hx hy
  smul_mem' a b hb := by
    change (a*b) • (u*e) ∈ L
    rw [mul_smul]; exact L.smul_mem a hb

theorem divide_unit (u : Sˣ) (e : S)
    (hb : ∀ y : S, ∃ a b : R, y = a • (1:S) + b • e) (x : S) :
    ∃ a b : R, x = a • u.val + b • (u.val * e) := by
  obtain ⟨a,b,h⟩ := hb (u⁻¹.val * x)
  refine ⟨a,b,?_⟩
  calc
    x = u.val * (u⁻¹.val * x) := (Units.mul_inv_cancel_left u x).symm
    _ = _ := by rw [h,mul_add,mul_smul_comm,mul_smul_comm,mul_one]

theorem order_coordinates (u : Sˣ) (e : S) (π : R) (i : ℕ)
    (hb : ∀ y : S, ∃ a b : R, y = a • (1:S) + b • e) (x : S) :
    (∃ a b : R, x = a • u.val + (π^i*b) • (u.val * e)) ↔
      ∃ (a : R) (y : S), x = u.val * (a • (1:S) + (π^i) • y) := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b • e,by rw [mul_add,mul_smul_comm,mul_one,← mul_smul,mul_smul_comm]⟩
  · rintro ⟨a,y,rfl⟩
    obtain ⟨c,b,rfl⟩ := hb y
    refine ⟨a+π^i*c,b,?_⟩
    rw [smul_add,← mul_smul,← mul_smul,← add_assoc,← add_smul,
      mul_add,mul_smul_comm,mul_one,mul_smul_comm]

theorem lattice [IsDomain R] [IsDiscreteValuationRing R]
    (L : Submodule R S) (u : Sˣ) (hu : u.val ∈ L) (e : S)
    (hb : ∀ y : S, ∃ a b : R, y = a • (1:S) + b • e)
    {π : R} (hp : Irreducible π) (n : ℕ)
    (hstable : ∀ x ∈ L, (π^n) • (x * e) ∈ L) :
    ∃ i ≤ n, ∀ x : S, x ∈ L ↔
      ∃ (a : R) (y : S), x = u.val * (a • (1:S) + (π^i) • y) := by
  have hm : π^n ∈ coefficients L u.val e := hstable _ hu
  have hne : coefficients L u.val e ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hm
    exact (pow_ne_zero _ hp.ne_zero) hm
  obtain ⟨i,hi⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hp
  rw [hi,Ideal.mem_span_singleton,pow_dvd_pow_iff hp.ne_zero hp.not_isUnit] at hm
  refine ⟨i,hm,fun x => ?_⟩
  rw [← order_coordinates u e π i hb]
  constructor
  · intro hx
    obtain ⟨a,b,rfl⟩ := divide_unit u e hb x
    have hm' : b ∈ coefficients L u.val e := by
      change b • (u.val*e) ∈ L
      simpa using L.sub_mem hx (L.smul_mem a hu)
    rw [hi,Ideal.mem_span_singleton] at hm'
    obtain ⟨c,rfl⟩ := hm'
    exact ⟨a,c,rfl⟩
  · rintro ⟨a,b,rfl⟩
    have hl : π^i*b ∈ coefficients L u.val e := by
      rw [hi,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    exact L.add_mem (L.smul_mem a hu) hl

end QV.Supply
