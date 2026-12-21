import CubeImprimitive
import CubeIdeal

/-! Correlations of two dilated cubic trace functions, including a linear
additive twist. The Dedekind-domain statement starts with primitive characters. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R]

def roots (ψ : AddChar R ℂ) (z : Rˣ) :=
    ∑ t : Rˣ, if t^3=z then ψ (3*t.val) else 0

def corr (K : Rˣ → ℂ) (ψ : AddChar R ℂ) (B : Rˣ) (T : R) :=
    ∑ z : Rˣ, K z * star (K (B*z)) * ψ (T*z.val)

def cubicCorr (ψ : AddChar R ℂ) (B : Rˣ) (T : R) :=
    ∑ ρ : Rˣ, if ρ^3=B then
          ∑ x : Rˣ, ψ (3*(1-ρ.val)*x.val+T*x.val^3) else 0

theorem sum_roots (ψ : AddChar R ℂ) (f : Rˣ → ℂ) :
    (∑ z : Rˣ, roots ψ z * f z) = ∑ x : Rˣ, ψ (3*x.val) * f (x^3) := by
  unfold roots
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem phase_pair (ψ : AddChar R ℂ) (T : R) (x ρ : Rˣ) :
    ψ (3*x.val) * (star (ψ (3*(ρ*x).val)) * ψ (T*(x^3).val)) =
    ψ (3*(1-ρ.val)*x.val+T*x.val^3) := by
  rw [star_phase,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
     Units.val_mul,Units.val_pow_eq_pow_val]
  congr 1
  ring

set_option backward.isDefEq.respectTransparency false in
theorem roots_corr (ψ : AddChar R ℂ) (B : Rˣ) (T : R) :
    corr (roots ψ) ψ B T = cubicCorr ψ B T := by
  unfold corr
  simp only [mul_assoc]
  rw [sum_roots ψ (fun z => star (roots ψ (B*z)) * ψ (T*z.val))]
  unfold cubicCorr
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  unfold roots
  rw [star_sum, sum_mul, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun ρ => ?_
  simp only [Equiv.coe_mulRight]
  simp only [mul_pow,mul_left_inj]
  split_ifs
  · exact (phase_pair ψ T x ρ).symm
  · simp

theorem scaled_corr (ψ : AddChar R ℂ) (B : Rˣ) (T : R)
    {κ : ℂ} (hκ : κ*star κ=1) (K : Rˣ → ℂ)
    (hk : ∀ z, K z = κ * roots ψ z) :
    corr K ψ B T = cubicCorr ψ B T := by
  rw [← roots_corr]
  unfold corr
  apply sum_congr rfl
  intro z _
  rw [hk,hk,star_mul]
  calc
    _ = (κ*star κ)*(roots ψ z * star (roots ψ (B*z))*ψ (T*z.val)) := by ring
    _ = _ := by rw [hκ,one_mul]

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A] (J : Ideal A)
    [Finite (A ⧸ J)] [Fintype (A ⧸ J*J)] [Fintype (MulChar (A ⧸ J*J) ℂ)]
    {ψ : AddChar (A ⧸ J*J) ℂ}

theorem square_primitive (hp : ψ.IsPrimitive) (h3 : IsUnit (3 : A ⧸ J*J))
    (hj : J ≠ 0) (z : (A ⧸ J*J)ˣ) :
    primitiveKernel ψ z = roots ψ z := by
  rw [primitive_complete (midnull J) (fun _ ht => kernel_hit (midmax J hj) ht) hp,square_formula J hp h3 hj]
  rfl

theorem square_corr (hp : ψ.IsPrimitive) (h3 : IsUnit (3 : A ⧸ J*J))
    (hj : J ≠ 0) (B : (A ⧸ J*J)ˣ) (T : A ⧸ J*J) :
    corr (primitiveKernel ψ) ψ B T = cubicCorr ψ B T := by
  rw [funext (square_primitive J hp h3 hj), roots_corr]

end QV.Cube
