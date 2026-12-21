import CubeScale
import CubeCard
import CubeNorm

/-! The normalized binary quadratic sum has modulus one over a pair
of annihilator ideals. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube

theorem energy_shift {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ x, f x) * star (∑ x, f x) = ∑ x, ∑ y, f (x+y) * star (f y) := by
  rw [star_sum,Fintype.sum_mul_sum,sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  symm
  exact Equiv.sum_comp (Equiv.addRight y) (fun x => f x * star (f y))

variable {R : Type*} [CommRing R] {I J : Ideal R}

theorem polar_identity (a b x y : R) :
    form (a+x) (b+y) + -form x y =
    form a b + (2*a+b)*x + (a+2*b)*y := by
  unfold form
  ring

theorem form_zero (hn : Null J) {a b : R} (ha : a ∈ J) (hb : b ∈ J) :
    form a b = 0 := by
  simp only [form,sq,hn a ha a ha,hn a ha b hb,hn b hb b hb,zero_add]

variable [Fintype R] [Fintype I] {ψ : AddChar R ℂ}

theorem shifted_form (hp : ψ.IsPrimitive) (hd : Dual I J) (hn : Null J)
    (h3 : IsUnit (3:R)) (v : I × I) :
   (∑ w : I × I, ψ (form (v+w).1.val (v+w).2.val) * star (ψ (form w.1.val w.2.val))) =
     if v.1.val ∈ J ∧ v.2.val ∈ J then (Fintype.card I : ℂ)^2 else 0 := by
  simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,star_phase,← AddChar.map_add_eq_mul,
    polar_identity,Fintype.sum_prod_type]
  simp only [AddChar.map_add_eq_mul,← mul_sum]
  rw [← sum_mul, ← mul_sum, sum_orth hp hd, sum_orth hp hd]
  have hh := polar_test (J:=J) h3 v.1.val v.2.val
  by_cases he : v.1.val ∈ J ∧ v.2.val ∈ J
  · obtain ⟨h₁,h₂⟩ := hh.mpr he
    rw [ite_eq_left he,ite_eq_left h₁,ite_eq_left h₂,form_zero hn he.1 he.2,
      AddChar.map_zero_eq_one,one_mul,sq]
  rw [ite_eq_right he]
  split_ifs <;> grind

variable [Fintype J]

theorem quad_energy (hp : ψ.IsPrimitive) (hd : Dual I J) (hle : J ≤ I)
    (h3 : IsUnit (3:R)) :
    quad I ψ * star (quad I ψ) = (Fintype.card R : ℂ)^2 := by
  have hn : Null J := fun x hx y hy => (hd x).mpr hx y (hle hy)
  unfold quad
  rw [energy_shift]
  simp_rw [shifted_form hp hd hn h3]
  rw [Fintype.sum_prod_type]
  have he (x : I) :
      (∑ y : I, if x.val ∈ J ∧ y.val ∈ J then (Fintype.card I : ℂ)^2 else 0)
       = if x.val ∈ J then Fintype.card J * (Fintype.card I : ℂ)^2 else 0 := by
    by_cases hx : x.val ∈ J
    · simp only [hx,true_and,ite_true]
      exact subideal_count hle _
    simp [hx]
  simp_rw [he]
  rw [subideal_count hle,← dual_card hp hd]
  ring

def scalar (I : Ideal R) [Fintype I] (ψ : AddChar R ℂ) :=
     quad I ψ / (Fintype.card R : ℂ)

theorem scalar_unit (hp : ψ.IsPrimitive) (hd : Dual I J) (hle : J ≤ I)
    (h3 : IsUnit (3:R)) : scalar I ψ * star (scalar I ψ) = 1 := by
  have hc : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [scalar,star_div₀,star_natCast,div_mul_div_comm,quad_energy hp hd hle h3]
  field_simp

end QV.Cube
